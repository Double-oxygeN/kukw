module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceComment
public import Kukw.AxiomCheck

/-!
# Checking the trace link comments of the implementation and the tests

`Kukw.TraceCommentCheck.read` reads the `kukw:` comments of the text of a file
of the implementation or the tests, and `Kukw.TraceCommentCheck.check` checks
them against the formal base of a project, as an environment shows it:

* a comment of a wrong form is reported with its error;
* a requirement after `implements`, or a criterion after `tests`, that is not
  declared, or whose requirement is withdrawn, is reported;
* a name after `follows` or `checks` that is not a declaration of the formal
  base is reported, and so is a name after `checks` that is neither a theorem
  nor a property or a trusted invariant of a Veil model;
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

/-- A trace link comment, as `Kukw.TraceComment.parse?` reads it, at its location. -/
structure Comment where
  /-- Where the comment is. -/
  loc : Location
  /-- The trace link, or the error of its form. -/
  read : Except String TraceComment
  deriving Repr, Inhabited

-- kukw: implements TRACE_005
/--
The trace link comments of the text `text` of the file `file`, whose line
comment is `lineComment`, in the order of their lines: on every line whose
text, after leading whitespace, starts with `lineComment`, the rest of the line,
if it is a trace link comment. The file is not lexed otherwise, so a line of a
string or of a block comment is read too.
-/
def read (file lineComment text : String) : Array Comment := Id.run do
  let mut comments := #[]
  for (line, i) in (text.splitOn "\n").zipIdx do
    let line := line.trimAsciiStart.toString
    unless line.startsWith lineComment do continue
    if let some read := TraceComment.parse? (line.drop lineComment.length).toString then
      comments := comments.push { loc := { file, line := i + 1 }, read }
  return comments

/-! ## The formal base -/

-- kukw: implements TRACE_005; follows TraceComments.Declaration
/-- What a declaration of the formal base is, as the check sees it. -/
inductive DeclarationKind where
  /-- A theorem. -/
  | theorem
  /-- A property, a temporal property or a trusted invariant of a Veil model, as `veilPropertyModel?` and `veilTemporalModel?` find it. `checks` accepts all of them. -/
  | property
  /-- Any other declaration, such as a definition or an action of a Veil model. -/
  | other
  deriving BEq, Repr, Inhabited

-- kukw: implements TRACE_005; follows TraceComments.FormalBase
/-- What the check sees of the formal base of a project. -/
structure FormalBase where
  /-- The IDs of the declared requirements. -/
  requirements : NameSet := {}
  /-- The IDs of the withdrawn requirements. -/
  withdrawn : NameSet := {}
  /-- The criteria of the declared requirements, in the order they are declared. -/
  criteria : Array Criterion := #[]
  /-- The declarations of the modules of the formal base, by their names as a `kukw:` comment writes them, with what each is. -/
  declarations : NameMap DeclarationKind := {}

-- kukw: implements TRACE_005; follows TraceComments.FormalBase.declares
/-- Whether `criterion`, such as `REQ_001.prints_id`, is a declared criterion of a declared requirement. -/
def FormalBase.declares (fb : FormalBase) (criterion : Name) : Bool :=
  fb.requirements.contains criterion.getPrefix && fb.criteria.any (·.fullName == criterion)

-- kukw: implements TRACE_005
/--
What the declaration `name` of `env`, whose information is `info`, is: a
theorem, a property, a temporal property or a trusted invariant of a Veil
model, or another declaration.
-/
def declarationKind (env : Environment) (name : Name) (info : ConstantInfo) : DeclarationKind :=
  if info.isTheorem then .theorem
  else if (veilPropertyModel? env name).isSome || (veilTemporalModel? env name).isSome then .property
  else .other

-- kukw: implements TRACE_005
/--
What the check sees of the formal base in `env`: its requirements, withdrawals
and criteria, and the declarations of its modules, `Requirements` and `Specs`
and the modules below them, with `declarationKind`. A private declaration is
named without its module. The environment is read with the proofs of its
theorems, so that a theorem whose proof is not exported is a theorem.
-/
def FormalBase.ofEnv (env : Environment) : FormalBase :=
  let env := env.setExporting false
  let declarations := env.constants.fold (init := ({} : NameMap DeclarationKind)) fun map name info =>
    if AxiomCheck.isInFormalBase env name then map.insert (privateToUserName name) (declarationKind env name info)
    else map
  { requirements := requirementIds env
    withdrawn := withdrawnRequirementIds env
    criteria := Kukw.criteria env
    declarations }

/-! ## The check -/

-- kukw: implements TRACE_005; follows TraceComments.Problem
/-- What the check reports. -/
inductive Problem where
  /-- A trace link comment of a wrong form, with its error. -/
  | malformed (loc : Location) (error : String)
  /-- A requirement after `implements` that is not declared. -/
  | undeclaredRequirement (loc : Location) (id : Name)
  /-- A requirement after `implements` that is withdrawn. -/
  | withdrawnRequirement (loc : Location) (id : Name)
  /-- A reference after `tests` that is not a declared criterion of a declared requirement. -/
  | undeclaredCriterion (loc : Location) (criterion : Name)
  /-- A reference after `tests` to a criterion of a withdrawn requirement. -/
  | withdrawnCriterion (loc : Location) (criterion : Name)
  /-- A name that is not a declaration of the formal base, after the word `word`, `follows` or `checks`. -/
  | unknownDeclaration (loc : Location) (word : String) (name : Name)
  /-- A name after `checks` that is a declaration of the formal base, but neither a theorem nor a property. -/
  | notProposition (loc : Location) (name : Name)
  /-- A criterion at `tested` that no comment of `tests` names. -/
  | missingTest (criterion : Name)
  deriving BEq, Repr, Inhabited

-- kukw: implements TRACE_005; follows TraceComments.requirementProblems
/-- What the check reports for the requirement `id` after `implements` at `loc`. -/
def requirementProblems (fb : FormalBase) (loc : Location) (id : Name) : Array Problem :=
  if fb.withdrawn.contains id then #[.withdrawnRequirement loc id]
  else if fb.requirements.contains id then #[]
  else #[.undeclaredRequirement loc id]

-- kukw: implements TRACE_005; follows TraceComments.criterionProblems
/-- What the check reports for the criterion `criterion` after `tests` at `loc`. -/
def criterionProblems (fb : FormalBase) (loc : Location) (criterion : Name) : Array Problem :=
  if fb.withdrawn.contains criterion.getPrefix then #[.withdrawnCriterion loc criterion]
  else if fb.declares criterion then #[]
  else #[.undeclaredCriterion loc criterion]

-- kukw: implements TRACE_005; follows TraceComments.declarationProblems
/-- What the check reports for the spec declaration `name` after the word of the kind `kind` at `loc`. -/
def declarationProblems (fb : FormalBase) (loc : Location) (kind : TraceComment.Kind) (name : Name) :
    Array Problem :=
  match fb.declarations.find? name, kind with
  | none, _ => #[.unknownDeclaration loc kind.declarationWord name]
  | some .other, .tests => #[.notProposition loc name]
  | some _, _ => #[]

-- kukw: implements TRACE_005; follows TraceComments.commentProblems
/-- What the check reports for the comment `c`. -/
def commentProblems (fb : FormalBase) (c : Comment) : Array Problem :=
  match c.read with
  | .error e => #[.malformed c.loc e]
  | .ok link =>
    let refs := match link.kind with
      | .implements => link.references.flatMap (requirementProblems fb c.loc)
      | .tests => link.references.flatMap (criterionProblems fb c.loc)
    refs ++ link.declarations.flatMap (declarationProblems fb c.loc link.kind)

-- kukw: implements TRACE_005; follows TraceComments.missingTests
/-- The criteria at `tested` that no comment of `tests` among `comments` names, in the order they are declared. -/
def missingTests (fb : FormalBase) (comments : Array Comment) : Array Criterion :=
  let tested := comments.foldl (init := ({} : NameSet)) fun set c =>
    match c.read with
    | .ok { kind := .tests, references, .. } => references.foldl NameSet.insert set
    | _ => set
  fb.criteria.filter fun c => c.level == .tested && !tested.contains c.fullName

-- kukw: implements TRACE_005; follows TraceComments.problems
/-- What the check reports: for each comment, in order, what it reports for it, then the criteria at `tested` that no test links to. -/
def problems (fb : FormalBase) (comments : Array Comment) : Array Problem :=
  comments.flatMap (commentProblems fb) ++ (missingTests fb comments).map (.missingTest ·.fullName)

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

-- kukw: implements TRACE_005
/--
Checks the trace link comments of the files `files` against the formal base of
`env`. `files` is `none` when `code` in `kukw.config.toml` is missing or
empty, so that the check reads no comments and every criterion at `tested` is
reported.
-/
def check (env : Environment) (files : Option (Array CodeFile)) : Result :=
  let fb := FormalBase.ofEnv env
  let comments := (files.getD #[]).flatMap fun f => read f.path f.lineComment f.text
  { fileCount := files.map (·.size)
    commentCount := comments.size
    testedCount := (fb.criteria.filter (·.level == .tested)).size
    problems := problems fb comments }

/-- `n` followed by `singular` when `n` is 1 and by `plural` otherwise. -/
private def count (n : Nat) (singular plural : String) : String :=
  s!"{n} {if n == 1 then singular else plural}"

-- kukw: implements TRACE_005
/-- The line of the report for `problem`. -/
def Problem.message : Problem → String
  | .malformed loc e => s!"error: {loc.file}:{loc.line}: {e}"
  | .undeclaredRequirement loc id =>
    s!"error: {loc.file}:{loc.line}: `implements` names {id}, which is not a declared requirement"
  | .withdrawnRequirement loc id =>
    s!"error: {loc.file}:{loc.line}: `implements` names {id}, which is withdrawn"
  | .undeclaredCriterion loc c =>
    s!"error: {loc.file}:{loc.line}: `tests` names {c}, which is not an acceptance criterion of a declared requirement"
  | .withdrawnCriterion loc c =>
    s!"error: {loc.file}:{loc.line}: `tests` names {c}, whose requirement {c.getPrefix} is withdrawn"
  | .unknownDeclaration loc word name =>
    s!"error: {loc.file}:{loc.line}: `{word}` names {name}, which is not a declaration of the formal base"
  | .notProposition loc name =>
    s!"error: {loc.file}:{loc.line}: `checks` names {name}, which is neither a theorem nor a property or a trusted invariant of a Veil model"
  | .missingTest c => s!"error: {c} is at tested, but no test links to it with `tests`"

-- kukw: implements TRACE_005, PROJ_002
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
