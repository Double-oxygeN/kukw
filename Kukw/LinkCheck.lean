module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck
public import Kukw.MissingLinks

/-!
# Checking the links to acceptance criteria

`Kukw.LinkCheck.check` checks the links of the specs to the acceptance criteria
of the requirements of an environment, as the verification level of each
criterion requires:

* a criterion at `proved` that no spec links to with `formalizes`;
* a criterion at `modelChecked` to which no property of a Veil model is linked
  inside its model;
* a link that the level of its criterion does not allow: to a criterion at
  `modelChecked`, a declaration that is not a declaration of a Veil model
  linked inside that model, and to a criterion at `proved`, a declaration that
  is neither a theorem nor a temporal property of a Veil model linked inside its
  model with its formula, or a theorem about the runs of a Veil model, whose
  proof may rest on invariants that nothing proves.

It also checks the `kukw:` comments of the implementation and the tests with
`Kukw.TraceCommentCheck.check`, which finds the criteria at `tested` that no
test links to, and finds what the implementation leaves out with
`Kukw.MissingLinks.check`. `kukw check-links` runs it on the formal base of a project and
the files that `code` in `kukw.config.toml` names.
-/

public section

namespace Kukw.LinkCheck

open Lean

/-- What a link of a spec links to a criterion, as the check sees it. -/
inductive Linked where
  /-- A theorem, linked with the proposition that it proves. -/
  | theorem
  /-- A theorem whose proposition is about the initial states, the transitions or the invariants of a Veil model. -/
  | modelTheorem
  -- kukw: implements linked_property; follows CriterionLinks.Linked.property
  /-- An `invariant` or a `safety` property of a Veil model, linked inside its model. -/
  | property
  -- kukw: implements linked_temporal_property; follows CriterionLinks.Linked.temporal
  /-- A temporal property of a Veil model, linked inside its model with its formula. -/
  | temporal
  /-- Another declaration of a Veil model, linked inside that model, such as an action or a ghost relation. -/
  | modelDeclaration
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements TRACE_003.no_property, TRACE_003.outside_model, TRACE_003.not_proof, TRACE_003.model_theorem
/--
What the link `link` links, as `formalizes` recorded it, which accepts only
theorems and declarations of a Veil model linked inside that model.
`modelTheorems` are the linked theorems about a Veil model, as `modelTheorems`
finds them.
-/
def linkedOf (link : TraceLink) (modelTheorems : NameSet := {}) : Linked :=
  if link.temporalProof.isSome then .temporal
  else if link.hasProposition then
    if modelTheorems.contains link.decl then .modelTheorem else .theorem
  else if link.modelProof.isSome then .property
  else .modelDeclaration

-- kukw: implements TRACE_003.outside_model, TRACE_003.not_proof, TRACE_003.model_theorem; follows CriterionLinks.allows_modelChecked, CriterionLinks.allows_proved, CriterionLinks.not_allows_proved_modelTheorem
/-- Whether a criterion at the level `level` allows a link of what `linked` is. -/
def allows : VerificationLevel → Linked → Bool
  | .modelChecked, linked => linked == .property || linked == .modelDeclaration
  | .proved, linked => linked == .theorem || linked == .temporal
  | _, _ => true

-- kukw: implements TRACE_003.reported; follows CriterionLinks.mem_unlinked
/-- The criteria among `criteria` at `proved` that none of `links` links to, in the order of `criteria`. -/
def unlinkedCriteria (criteria : Array Criterion) (links : Array TraceLink) : Array Criterion :=
  criteria.filter fun c => c.level == .proved && links.all (·.criterion != c.fullName)

-- kukw: implements TRACE_003.no_property; follows CriterionLinks.mem_withoutProperty
/--
The criteria among `criteria` at `modelChecked` to which none of `links` links
a property of a Veil model inside its model, in the order of `criteria`.
-/
def criteriaWithoutProperty (criteria : Array Criterion) (links : Array TraceLink) : Array Criterion :=
  criteria.filter fun c =>
    c.level == .modelChecked && links.all fun l => l.criterion != c.fullName || linkedOf l != .property

-- kukw: implements TRACE_003.outside_model, TRACE_003.not_proof, TRACE_003.model_theorem; follows CriterionLinks.mem_disallowed
/--
The links among `links` that the level of their criterion, among `criteria`,
does not allow, each with its criterion, in the order of `criteria` and then of
`links`. `modelTheorems` are the linked theorems about a Veil model.
-/
def disallowedLinks (criteria : Array Criterion) (links : Array TraceLink) (modelTheorems : NameSet := {}) :
    Array (Criterion × TraceLink) :=
  criteria.flatMap fun c =>
    (links.filter fun l => l.criterion == c.fullName && !allows c.level (linkedOf l modelTheorems)).map (c, ·)

/-! ## The theorems about a Veil model -/

/--
Whether `decl` is what Veil assembles, for a Veil model of `env`, of its initial
states, its transitions or its invariants. The names below the name of the model
are Veil's, and are written here so that this module does not import Veil; the
tests check that they agree.
-/
def isModelAssembly (env : Environment) (decl : Name) : Bool :=
  let names := #[veilInvariantsName, `Safeties, `Init, `NextAct, `Next, `NextTr, `NextStep, `relationalTransitionSystem]
  names.any (·.isSuffixOf decl) && decl.getPrefix != .anonymous &&
    #[veilInvariantsName, `Init, `NextStep].all fun part => env.contains (decl.getPrefix ++ part)

/-- The constants that the statement of `info` uses, and those that its meaning rests on: the value of a definition, and the constructors of an inductive type, but not the proof of a theorem. -/
private def meaningConstants (info : ConstantInfo) : Array Name :=
  let ofType := info.type.getUsedConstants
  match info with
  | .defnInfo d => ofType ++ d.value.getUsedConstants
  | .opaqueInfo o => ofType ++ o.value.getUsedConstants
  | .inductInfo i => ofType ++ i.ctors.toArray
  | _ => ofType

/--
Whether the statement of `start` is about a Veil model of `env`, directly or
through the definitions that it uses, however deep. `clean` are the declarations
that are known not to be.
-/
private def isAboutModel (env : Environment) (start : Name) : StateM NameSet Bool := do
  let clean ← get
  let mut seen := clean.insert start
  let mut pending := (env.find? start).elim #[] (·.type.getUsedConstants)
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    if isModelAssembly env name then return true
    seen := seen.insert name
    if let some info := env.find? name then
      pending := pending ++ meaningConstants info
  set seen
  return false

-- kukw: implements TRACE_003.model_theorem
/--
The theorems that `links` link whose propositions are about the initial states,
the transitions or the invariants of a Veil model of `env`, directly or through
definitions. The environment is read with the values of its definitions, also
those that their modules do not export.
-/
def modelTheorems (env : Environment) (links : Array TraceLink) : NameSet :=
  let env := env.setExporting false
  let find : StateM NameSet NameSet := links.foldlM (init := {}) fun found link => do
    if link.hasProposition && link.temporalProof.isNone && (← isAboutModel env link.decl) then
      return found.insert link.decl
    return found
  find.run' {}

/-- What `check` found. -/
structure Result where
  /-- The number of criteria at `proved`. -/
  provedCount : Nat := 0
  /-- The number of criteria at `modelChecked`. -/
  modelCheckedCount : Nat := 0
  /-- The criteria at `proved` that no spec links to. -/
  unlinked : Array Criterion := #[]
  /-- The criteria at `modelChecked` to which no property of a Veil model is linked inside its model. -/
  withoutProperty : Array Criterion := #[]
  /-- The links that the level of their criterion does not allow, with their criteria. -/
  disallowed : Array (Criterion × TraceLink) := #[]
  /-- What the check of the trace link comments of the implementation and the tests found. -/
  comments : TraceCommentCheck.Result := {}
  /-- What the check of the links that the implementation leaves out found. -/
  implementation : MissingLinks.Result := {}
  deriving Repr, Inhabited

/-- Whether the check passed: it found nothing in the links of the specs, and the check of the comments and that of the implementation passed. -/
def Result.isOk (result : Result) : Bool :=
  result.unlinked.isEmpty && result.withoutProperty.isEmpty && result.disallowed.isEmpty &&
    result.comments.isOk && result.implementation.isOk

/--
Checks the links to the criteria of the requirements declared in `env`, and the
trace link comments of the files `files` of the implementation and the tests,
which is `none` when `code` in `kukw.config.toml` is missing or empty.
-/
def check (env : Environment) (files : Option (Array TraceCommentCheck.CodeFile)) : Result :=
  let all := Kukw.criteria env
  let links := traceLinks env
  { provedCount := (all.filter (·.level == .proved)).size
    modelCheckedCount := (all.filter (·.level == .modelChecked)).size
    unlinked := unlinkedCriteria all links
    withoutProperty := criteriaWithoutProperty all links
    disallowed := disallowedLinks all links (modelTheorems env links)
    comments := TraceCommentCheck.check env files
    implementation := MissingLinks.check env (TraceCommentCheck.commentsOf files) }

-- kukw: implements TRACE_003.outside_model, TRACE_003.not_proof, TRACE_003.model_theorem
/-- The line of the report for the link `link` to the criterion `c`, which its level does not allow. -/
def disallowedMessage (c : Criterion) (link : TraceLink) : String :=
  let decl := privateToUserName link.decl
  match c.level with
  | .modelChecked =>
    s!"error: {c.fullName} is at modelChecked, but it links {decl}, which is not a declaration of a Veil model linked inside that model"
  | _ =>
    if link.hasProposition then
      s!"error: {c.fullName} is at proved, but it links {decl}, a theorem about a Veil model, whose proof may rest on invariants that nothing proves: link a temporal property of the model with its formula, inside the model"
    else
      s!"error: {c.fullName} is at proved, but it links {decl}, which is neither a theorem nor a temporal property of a Veil model linked inside its model with its formula"

/-- `n` criteria, with the noun in the singular when `n` is 1. -/
private def criteriaCount (n : Nat) : String :=
  s!"{n} {if n == 1 then "criterion" else "criteria"}"

-- kukw: implements TRACE_003.reported, TRACE_003.no_property
/-- The report of `result`, in lines of text: that of the links of the specs, that of the comments, and that of the implementation. -/
def Result.report (result : Result) : String := Id.run do
  let mut lines := #[s!"Checked the links to {criteriaCount result.provedCount} at proved and {criteriaCount result.modelCheckedCount} at modelChecked."]
  for c in result.unlinked do
    lines := lines.push s!"error: {c.fullName} is at proved, but no spec links to it with `formalizes`"
  for c in result.withoutProperty do
    lines := lines.push s!"error: {c.fullName} is at modelChecked, but no property of a Veil model is linked to it inside its model"
  for (c, link) in result.disallowed do
    lines := lines.push (disallowedMessage c link)
  lines := lines ++ result.comments.lines ++ result.implementation.lines
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.LinkCheck

end
