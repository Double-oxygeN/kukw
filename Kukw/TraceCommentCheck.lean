module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceComment
public import Kukw.LinkRange
public import Kukw.AxiomCheck
public import Kukw.FollowedDeclarations

/-!
# Checking the trace link comments of the implementation and the tests

`Kukw.TraceCommentCheck.read` reads the `kukw:` comments of the text of a file
of the implementation or the tests, and `Kukw.TraceCommentCheck.check` checks
them against the formal base of a project, as an environment shows it:

* a comment of a wrong form is reported with its error;
* an acceptance criterion that a test names and that is not declared, or whose
  requirement is withdrawn, is reported;
* a name after `follows` or `checks` that is not a declaration of the formal
  base is reported, and so is a name after `checks` that is neither a theorem
  nor a property or a trusted invariant of a Veil model;
* a name after `follows` that is neither linked to a term by a spec, nor one that a
  link to a criterion lets code follow, is reported;
* a criterion at `tested` that no comment of `tests` names is reported.

`kukw check-links` runs it on the files that `code` in `kukw.config.toml`
names, after the check of the links of the specs of `Kukw.LinkCheck`.
-/

public section

namespace Kukw.TraceCommentCheck

open Lean

/-! ## Reading the comments -/

/-- Where a comment is: the path of its file, relative to the root of the project, and its line, from 1. -/
structure Location where
  /-- The path of the file, such as `Kukw/Cli.lean`. -/
  file : String
  /-- The line, from 1. -/
  line : Nat
  deriving BEq, Repr, Inhabited

-- kukw: follows TraceComments.Comment
/-- A trace link comment, as `Kukw.TraceComment.parse?` reads it, at its location, with its range. -/
structure Comment where
  /-- Where the comment is. -/
  loc : Location
  /-- The lines of the file that the comment covers. -/
  range : LinkRange
  /-- The trace link, or the error of its form. -/
  read : Except String TraceComment
  deriving Repr, Inhabited

-- kukw: follows LinkRanges.comments
/--
The trace link comments of the text `text` of the file `file`, whose line
comment is `lineComment`, in the order of their lines: on every line whose
text, after leading whitespace, starts with `lineComment`, the rest of the line,
if it is a trace link comment. The file is not lexed otherwise, so a line of a
string or of a block comment is read too.
-/
def read (file lineComment text : String) : Array Comment := Id.run do
  let lines := LinkRange.linesOf lineComment text
  let mut comments := #[]
  for (line, i) in lines.zipIdx do
    if let .comment _ read := line then
      comments := comments.push { loc := { file, line := i + 1 }, range := LinkRange.range lines i, read }
  return comments
-- kukw: end

/-! ## The formal base -/

-- kukw: follows DeclarationKinds.Kind
/-- What a declaration of the formal base is, as the check sees it. -/
inductive DeclarationKind where
  /-- A theorem. -/
  | theorem
  -- kukw: follows DeclarationKinds.VeilProperty
  /-- A property or a trusted invariant of a Veil model, which `veilPropertyModel?` does not tell apart. `checks` accepts both. -/
  | property
  -- kukw: follows DeclarationKinds.TemporalProperty
  /-- A temporal property of a Veil model, as `veilTemporalModel?` finds it. -/
  | temporal
  -- kukw: end
  /-- Any other declaration, such as a definition or an action of a Veil model. -/
  | other
  deriving BEq, Repr, Inhabited

-- kukw: follows FormalBases.FormalBase
/--
What the check sees of the formal base of a project: the part of it that the
comments are checked against, prepared for lookup by name. The other commands read
the rest from the environment, such as the links with `traceLinks` and `termLinks`,
and which declarations belong to the formal base with `AxiomCheck.isInFormalBase`.
-/
structure FormalBase where
  /-- The IDs of the declared requirements. -/
  requirements : NameSet := {}
  /-- The IDs of the withdrawn requirements. -/
  withdrawn : NameSet := {}
  /-- The criteria of the declared requirements, in the order they are declared. -/
  criteria : Array Criterion := #[]
  /-- The declarations that the specs link to terms, by their names as a `kukw:` comment writes them. -/
  termDeclarations : NameSet := {}
  /-- The declarations that the links to criteria let code follow, by their names as a `kukw:` comment writes them. -/
  followable : NameSet := {}
  /-- The declarations of the modules of the formal base, by their names as a `kukw:` comment writes them, with what each is. -/
  declarations : NameMap DeclarationKind := {}

-- kukw: follows FormalBases.FormalBase.declares
/-- Whether `criterion`, such as `REQ_001.prints_id`, is a declared criterion of a declared requirement. -/
def FormalBase.declares (fb : FormalBase) (criterion : Name) : Bool :=
  fb.requirements.contains criterion.getPrefix && fb.criteria.any (·.fullName == criterion)

-- kukw: end
/--
What the declaration `name` of `env`, whose information is `info`, is: a
theorem, a property, a temporal property or a trusted invariant of a Veil
model, or another declaration.
-/
def declarationKind (env : Environment) (name : Name) (info : ConstantInfo) : DeclarationKind :=
  if info.isTheorem then .theorem
  else if (veilPropertyModel? env name).isSome then .property
  else if (veilTemporalModel? env name).isSome then .temporal
  else .other

/--
What the check sees of the formal base in `env`: its requirements, withdrawals,
criteria, what its links let code follow, and the declarations of its modules, `Requirements` and `Specs`
and the modules below them, with `declarationKind`. A private declaration is
named without its module, and a component of the state or the theory of a Veil model
also as `componentName?` names it. The environment is read with the proofs of its
theorems, so that a theorem whose proof is not exported is a theorem.
-/
def FormalBase.ofEnv (env : Environment) : FormalBase :=
  let env := env.setExporting false
  let declarations := env.constants.fold (init := ({} : NameMap DeclarationKind)) fun map name info =>
    if AxiomCheck.isInFormalBase env name then
      let map := map.insert (privateToUserName name) (declarationKind env name info)
      (componentName? env name).elim map (map.insert · .other)
    else map
  { requirements := requirementIds env
    withdrawn := withdrawnRequirementIds env
    criteria := Kukw.criteria env
    termDeclarations := (termLinks env).foldl (fun set l => set.insert (privateToUserName l.decl)) {}
    followable := (FollowedDeclarations.ofLinks env (traceLinks env)).foldl (fun set f => f.all.foldl NameSet.insert set) {}
    declarations }

/-! ## The check -/

-- kukw: follows TraceComments.Problem
/-- What the check reports. -/
inductive Problem where
  /-- A trace link comment of a wrong form, with its error. -/
  | malformed (loc : Location) (error : String)
  /-- A criterion after `tests` that is not a declared criterion of a declared requirement. -/
  | undeclaredCriterion (loc : Location) (criterion : Name)
  /-- A criterion of a withdrawn requirement after `tests`. -/
  | withdrawnCriterion (loc : Location) (criterion : Name)
  /-- A name that is not a declaration of the formal base, after the word `word`, `follows` or `checks`. -/
  | unknownDeclaration (loc : Location) (word : String) (name : Name)
  /-- A name after `checks` that is a declaration of the formal base, but neither a theorem nor a property. -/
  | notProposition (loc : Location) (name : Name)
  /-- A name after `follows` that is a declaration of the formal base, but neither linked to a term nor one that a link to a criterion lets code follow. -/
  | unlinkedDeclaration (loc : Location) (name : Name)
  /-- A criterion at `tested` that no comment of `tests` names. -/
  | missingTest (criterion : Name)
  deriving BEq, Repr, Inhabited

-- kukw: follows TraceComments.canFollow
/-- Whether code can follow the declaration `name`: a spec links it to a term, or a link to a criterion lets code follow it. -/
def FormalBase.canFollow (fb : FormalBase) (name : Name) : Bool :=
  fb.termDeclarations.contains name || fb.followable.contains name

-- kukw: follows TraceComments.criterionProblems
/-- What the check reports for the criterion `criterion` after `tests` at `loc`. -/
def criterionProblems (fb : FormalBase) (loc : Location) (criterion : Name) : Array Problem :=
  if fb.withdrawn.contains criterion.getPrefix then #[.withdrawnCriterion loc criterion]
  else if fb.declares criterion then #[]
  else #[.undeclaredCriterion loc criterion]

-- kukw: follows TraceComments.declarationProblems
/-- What the check reports for the spec declaration `name` after the word of the kind `kind` at `loc`. -/
def declarationProblems (fb : FormalBase) (loc : Location) (kind : TraceComment.Kind) (name : Name) :
    Array Problem :=
  match fb.declarations.find? name, kind with
  | none, _ => #[.unknownDeclaration loc kind.declarationWord name]
  | some .other, .tests => #[.notProposition loc name]
  | some _, _ => #[]

-- kukw: follows TraceComments.followProblems
/-- What the check reports for the names `names` after `follows` at `loc`, apart from those that are no declarations of the formal base. -/
def followProblems (fb : FormalBase) (loc : Location) (names : Array Name) : Array Problem :=
  (names.filter fun d => fb.declarations.contains d && !fb.canFollow d).map (.unlinkedDeclaration loc)

-- kukw: follows TraceComments.commentProblems
/-- What the check reports for the comment `c`. -/
def commentProblems (fb : FormalBase) (c : Comment) : Array Problem :=
  match c.read with
  | .error e => #[.malformed c.loc e]
  | .ok link =>
    link.references.flatMap (criterionProblems fb c.loc) ++
      link.declarations.flatMap (declarationProblems fb c.loc link.kind) ++
      if link.kind == .follows then followProblems fb c.loc link.declarations else #[]

-- kukw: follows TraceComments.missingTests
/-- The criteria at `tested` that no comment of `tests` among `comments` names, in the order they are declared. -/
def missingTests (fb : FormalBase) (comments : Array Comment) : Array Criterion :=
  let tested := comments.foldl (init := ({} : NameSet)) fun set c =>
    match c.read with
    | .ok { kind := .tests, references, .. } => references.foldl NameSet.insert set
    | _ => set
  fb.criteria.filter fun c => c.level == .tested && !tested.contains c.fullName

-- kukw: follows TraceComments.problems
/-- What the check reports: for each comment, in order, what it reports for it, then the criteria at `tested` that no test links to. -/
def problems (fb : FormalBase) (comments : Array Comment) : Array Problem :=
  comments.flatMap (commentProblems fb) ++ (missingTests fb comments).map (.missingTest ·.fullName)

-- kukw: end
/-- A file of the implementation or the tests that the check reads. -/
structure CodeFile where
  /-- The path of the file, relative to the root of the project, such as `Kukw/Cli.lean`. -/
  path : String
  /-- The line comment of the file, such as `--`. -/
  lineComment : String
  /-- The text of the file. -/
  text : String
  deriving Repr, Inhabited

/-- What `check` found. -/
structure Result where
  /--
  The number of files whose comments it read, or `none` when `code` in
  `kukw.config.toml` is missing or empty, so that it read no comments. When
  `code` is set and its patterns match no file, it is `some 0`.
  -/
  fileCount : Option Nat := none
  /-- The number of trace link comments that it read. -/
  commentCount : Nat := 0
  /-- The number of criteria at `tested`. -/
  testedCount : Nat := 0
  /-- What it reports. -/
  problems : Array Problem := #[]
  deriving Repr, Inhabited

/-- Whether the check passed. -/
def Result.isOk (result : Result) : Bool :=
  result.problems.isEmpty

/-- The trace link comments of the files `files`, or none when `files` is `none`, because `code` in `kukw.config.toml` is missing or empty. -/
def commentsOf (files : Option (Array CodeFile)) : Array Comment :=
  (files.getD #[]).flatMap fun f => read f.path f.lineComment f.text

/--
Checks the trace link comments of the files `files` against the formal base of
`env`. `files` is `none` when `code` in `kukw.config.toml` is missing or
empty, so that the check reads no comments and every criterion at `tested` is
reported.
-/
def check (env : Environment) (files : Option (Array CodeFile)) : Result :=
  let fb := FormalBase.ofEnv env
  let comments := commentsOf files
  { fileCount := files.map (·.size)
    commentCount := comments.size
    testedCount := (fb.criteria.filter (·.level == .tested)).size
    problems := problems fb comments }

/-- `n` followed by `singular` when `n` is 1 and by `plural` otherwise. -/
private def count (n : Nat) (singular plural : String) : String :=
  s!"{n} {if n == 1 then singular else plural}"

/-- The line of the report for `problem`. -/
def Problem.message : Problem → String
  | .malformed loc e => s!"error: {loc.file}:{loc.line}: {e}"
  | .undeclaredCriterion loc c =>
    s!"error: {loc.file}:{loc.line}: `tests` names {c}, which is not an acceptance criterion of a declared requirement"
  | .withdrawnCriterion loc c =>
    s!"error: {loc.file}:{loc.line}: `tests` names {c}, whose requirement {c.getPrefix} is withdrawn"
  | .unknownDeclaration loc word name =>
    s!"error: {loc.file}:{loc.line}: `{word}` names {name}, which is not a declaration of the formal base"
  | .notProposition loc name =>
    s!"error: {loc.file}:{loc.line}: `checks` names {name}, which is neither a theorem nor a property or a trusted invariant of a Veil model"
  | .unlinkedDeclaration loc name =>
    s!"error: {loc.file}:{loc.line}: `follows` names {name}, which is neither linked to a term by a spec, nor a definition, a type, or an action or a component of a Veil model that a proposition of an acceptance criterion rests on"
  | .missingTest c => s!"error: {c} is at tested, but no test links to it with `tests`"

/-- The lines of the report of `result`. -/
def Result.lines (result : Result) : Array String :=
  let tested := count result.testedCount "criterion" "criteria"
  let header := match result.fileCount with
    | some files =>
      #[s!"Checked {count result.commentCount "trace link comment" "trace link comments"} in {count files "file" "files"}, and the tests of {tested} at tested."]
    | none =>
      #["Read no trace link comments, because kukw.config.toml sets no `code`.",
        s!"Checked the tests of {tested} at tested."]
  header ++ result.problems.map (·.message)

end Kukw.TraceCommentCheck

end
