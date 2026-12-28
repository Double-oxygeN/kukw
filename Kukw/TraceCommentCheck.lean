module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceComment
public import Kukw.LinkRange
public import Kukw.AxiomCheck
public import Kukw.FollowedDefinitions

/-!
# Checking the trace link comments of the implementation and the tests

`Kukw.TraceCommentCheck.read` reads the `kukw:` comments of the text of a file
of the implementation or the tests, and `Kukw.TraceCommentCheck.check` checks
them against the formal base of a project, as an environment shows it:

* a comment of a wrong form is reported with its error;
* an acceptance criterion that a comment names and that is not declared, or whose
  requirement is withdrawn, and a term that is not declared, is reported;
* a name after `follows` or `checks` that is not a declaration of the formal
  base is reported, and so is a name after `checks` that is neither a theorem
  nor a property or a trusted invariant of a Veil model;
* a name after `follows` that is neither a type that a spec links to a term that
  the comment names, nor a definition that a criterion that it names lets the code
  follow is reported, when all of these are declared;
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

/-- A trace link comment, as `Kukw.TraceComment.parse?` reads it, at its location, with its range. -/
structure Comment where
  /-- Where the comment is. -/
  loc : Location
  /-- The lines of the file that the comment covers. -/
  range : LinkRange
  /-- The trace link, or the error of its form. -/
  read : Except String TraceComment
  deriving Repr, Inhabited

-- kukw: implements TRACE_005.reads_comments, VIEW_001.test_links, VIEW_001.implementation_links, VIEW_001.term_implementations; follows LinkRanges.comments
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

/-- What a declaration of the formal base is, as the check sees it. -/
inductive DeclarationKind where
  /-- A theorem. -/
  | theorem
  -- kukw: implements veil_property; follows DeclarationKinds.VeilProperty
  /-- A property or a trusted invariant of a Veil model, which `veilPropertyModel?` does not tell apart. `checks` accepts both. -/
  | property
  -- kukw: implements temporal_property; follows DeclarationKinds.TemporalProperty
  /-- A temporal property of a Veil model, as `veilTemporalModel?` finds it. -/
  | temporal
  -- kukw: end
  /-- Any other declaration, such as a definition or an action of a Veil model. -/
  | other
  deriving BEq, Repr, Inhabited

-- kukw: implements formal_base; follows FormalBases.FormalBase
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
  /-- The reference names of the terms of the glossary. -/
  terms : NameSet := {}
  /-- For each criterion, by its full name, the definitions that it lets the code follow, and for each term, by its reference name, the types that the specs link to it, by their names as a `kukw:` comment writes them. -/
  followable : NameMap NameSet := {}
  /-- The declarations of the modules of the formal base, by their names as a `kukw:` comment writes them, with what each is. -/
  declarations : NameMap DeclarationKind := {}

-- kukw: implements TRACE_005.criterion_resolved; follows FormalBases.FormalBase.declares
/-- Whether `criterion`, such as `REQ_001.prints_id`, is a declared criterion of a declared requirement. -/
def FormalBase.declares (fb : FormalBase) (criterion : Name) : Bool :=
  fb.requirements.contains criterion.getPrefix && fb.criteria.any (·.fullName == criterion)

-- kukw: implements TRACE_005.reads_formal_base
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
criteria and terms, what these let the code follow, and the declarations of its modules, `Requirements` and `Specs`
and the modules below them, with `declarationKind`. A private declaration is
named without its module. The environment is read with the proofs of its
theorems, so that a theorem whose proof is not exported is a theorem.
-/
def FormalBase.ofEnv (env : Environment) : FormalBase :=
  let env := env.setExporting false
  let declarations := env.constants.fold (init := ({} : NameMap DeclarationKind)) fun map name info =>
    if AxiomCheck.isInFormalBase env name then map.insert (privateToUserName name) (declarationKind env name info)
    else map
  let add (map : NameMap NameSet) (ref : Name) (names : NameSet) : NameMap NameSet :=
    map.insert ref (names.foldl NameSet.insert ((map.find? ref).getD {}))
  let ofCriteria := (FollowedDefinitions.ofLinks env (traceLinks env)).foldl (fun map (l, names) => add map l.criterion names) {}
  { requirements := requirementIds env
    withdrawn := withdrawnRequirementIds env
    criteria := Kukw.criteria env
    terms := (glossaryTerms env).foldl (fun set t => set.insert t.name) {}
    followable := (termLinks env).foldl (fun map l => add map l.term (({} : NameSet).insert (privateToUserName l.decl))) ofCriteria
    declarations }

/-! ## The check -/

/-- What the check reports. -/
inductive Problem where
  /-- A trace link comment of a wrong form, with its error. -/
  | malformed (loc : Location) (error : String)
  /-- A criterion after the word `word`, `implements` or `tests`, that is not a declared criterion of a declared requirement. -/
  | undeclaredCriterion (loc : Location) (word : String) (criterion : Name)
  /-- A criterion of a withdrawn requirement after the word `word`, `implements` or `tests`. -/
  | withdrawnCriterion (loc : Location) (word : String) (criterion : Name)
  /-- A term after `implements` that is not declared. -/
  | undeclaredTerm (loc : Location) (term : Name)
  /-- A name that is not a declaration of the formal base, after the word `word`, `follows` or `checks`. -/
  | unknownDeclaration (loc : Location) (word : String) (name : Name)
  /-- A name after `checks` that is a declaration of the formal base, but neither a theorem nor a property. -/
  | notProposition (loc : Location) (name : Name)
  /-- A name after `follows` that is a declaration of the formal base, but that no criterion and no term that the comment names lets the code follow. -/
  | unlinkedDeclaration (loc : Location) (name : Name)
  /-- A criterion at `tested` that no comment of `tests` names. -/
  | missingTest (criterion : Name)
  deriving BEq, Repr, Inhabited

-- kukw: implements TRACE_005.term_resolved; follows TraceComments.termProblems
/-- What the check reports for the term `term` after `implements` at `loc`. -/
def termProblems (fb : FormalBase) (loc : Location) (term : Name) : Array Problem :=
  if fb.terms.contains term then #[] else #[.undeclaredTerm loc term]

-- kukw: implements TRACE_005.criterion_resolved; follows TraceComments.criterionProblems
/-- What the check reports for the criterion `criterion` after the word of the kind `kind` at `loc`. -/
def criterionProblems (fb : FormalBase) (loc : Location) (kind : TraceComment.Kind) (criterion : Name) :
    Array Problem :=
  if fb.withdrawn.contains criterion.getPrefix then #[.withdrawnCriterion loc kind.word criterion]
  else if fb.declares criterion then #[]
  else #[.undeclaredCriterion loc kind.word criterion]

-- kukw: implements TRACE_005.declaration_resolved, TRACE_005.checks_proposition; follows TraceComments.declarationProblems
/-- What the check reports for the spec declaration `name` after the word of the kind `kind` at `loc`. -/
def declarationProblems (fb : FormalBase) (loc : Location) (kind : TraceComment.Kind) (name : Name) :
    Array Problem :=
  match fb.declarations.find? name, kind with
  | none, _ => #[.unknownDeclaration loc kind.declarationWord name]
  | some .other, .tests => #[.notProposition loc name]
  | some _, _ => #[]

-- kukw: implements TRACE_005.malformed, TRACE_005.follows_linked, TRACE_005.nothing_else; follows TraceComments.commentProblems
/-- Whether the criterion or the term `ref` lets the code follow the declaration `decl`. -/
def FormalBase.letsFollow (fb : FormalBase) (ref decl : Name) : Bool :=
  (fb.followable.find? ref).any (·.contains decl)

/--
What the check reports for the comment `c`. The names after `follows` are
compared with what these let the code follow only when everything that the comment names
is declared, so that one mistake is reported once.
-/
def commentProblems (fb : FormalBase) (c : Comment) : Array Problem :=
  match c.read with
  | .error e => #[.malformed c.loc e]
  | .ok link =>
    let refs := link.references.flatMap fun ref =>
      if TraceComment.isTerm ref then termProblems fb c.loc ref else criterionProblems fb c.loc link.kind ref
    let unlinked := if link.kind == .implements && refs.isEmpty then
        link.declarations.filter fun d => fb.declarations.contains d && !link.references.any (fb.letsFollow · d)
      else #[]
    refs ++ link.declarations.flatMap (declarationProblems fb c.loc link.kind) ++
      unlinked.map (.unlinkedDeclaration c.loc)

-- kukw: implements TRACE_005.missing_test; follows TraceComments.missingTests
/-- The criteria at `tested` that no comment of `tests` among `comments` names, in the order they are declared. -/
def missingTests (fb : FormalBase) (comments : Array Comment) : Array Criterion :=
  let tested := comments.foldl (init := ({} : NameSet)) fun set c =>
    match c.read with
    | .ok { kind := .tests, references, .. } => references.foldl NameSet.insert set
    | _ => set
  fb.criteria.filter fun c => c.level == .tested && !tested.contains c.fullName

-- kukw: implements TRACE_005.nothing_else; follows TraceComments.problems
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

/-- The trace link comments of the files `files`, or none when `files` is `none`, because `code` in `kukw.config.toml` is missing or empty. -/
def commentsOf (files : Option (Array CodeFile)) : Array Comment :=
  (files.getD #[]).flatMap fun f => read f.path f.lineComment f.text

-- kukw: implements TRACE_005.report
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

-- kukw: implements TRACE_005.report
/-- The line of the report for `problem`. -/
def Problem.message : Problem → String
  | .malformed loc e => s!"error: {loc.file}:{loc.line}: {e}"
  | .undeclaredCriterion loc word c =>
    s!"error: {loc.file}:{loc.line}: `{word}` names {c}, which is not an acceptance criterion of a declared requirement"
  | .withdrawnCriterion loc word c =>
    s!"error: {loc.file}:{loc.line}: `{word}` names {c}, whose requirement {c.getPrefix} is withdrawn"
  | .undeclaredTerm loc term =>
    s!"error: {loc.file}:{loc.line}: `implements` names {term}, which is not a term of the glossary"
  | .unknownDeclaration loc word name =>
    s!"error: {loc.file}:{loc.line}: `{word}` names {name}, which is not a declaration of the formal base"
  | .notProposition loc name =>
    s!"error: {loc.file}:{loc.line}: `checks` names {name}, which is neither a theorem nor a property or a trusted invariant of a Veil model"
  | .unlinkedDeclaration loc name =>
    s!"error: {loc.file}:{loc.line}: `follows` names {name}, which is neither a definition that a criterion that the comment names lets the code follow, nor a type linked to a term that it names"
  | .missingTest c => s!"error: {c} is at tested, but no test links to it with `tests`"

-- kukw: implements TRACE_005.report, PROJ_002.not_set_reported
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
