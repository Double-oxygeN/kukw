module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck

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
  is neither a theorem nor a property of a Veil model linked inside its model.

It also checks the `kukw:` comments of the implementation and the tests with
`Kukw.TraceCommentCheck.check`, which finds the criteria at `tested` that no
test links to. `kukw check-links` runs it on the formal base of a project and
the files that `code` in `kukw.config.toml` names.
-/

public section

namespace Kukw.LinkCheck

open Lean

-- kukw: implements TRACE_003; follows CriterionLinks.Linked
/-- What a link of a spec links to a criterion, as the check sees it. -/
inductive Linked where
  /-- A theorem, linked with the proposition that it proves. -/
  | theorem
  /-- A property of a Veil model, linked inside its model. -/
  | property
  /-- Another declaration of a Veil model, linked inside that model, such as an action or a ghost relation. -/
  | modelDeclaration
  /-- Any other declaration, such as a definition, or a declaration of a Veil model linked outside its model. -/
  | other
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements TRACE_003
/-- What the link `link` links, as `formalizes` recorded it. -/
def linkedOf (link : TraceLink) : Linked :=
  if link.hasProposition then .theorem
  else if link.modelProof.isSome then .property
  else if link.inModel then .modelDeclaration
  else .other

-- kukw: implements TRACE_003; follows CriterionLinks.allows
/-- Whether a criterion at the level `level` allows a link of what `linked` is. -/
def allows : VerificationLevel → Linked → Bool
  | .modelChecked, linked => linked == .property || linked == .modelDeclaration
  | .proved, linked => linked == .theorem || linked == .property
  | _, _ => true

-- kukw: implements TRACE_003; follows CriterionLinks.unlinked
/-- The criteria among `criteria` at `proved` that none of `links` links to, in the order of `criteria`. -/
def unlinkedCriteria (criteria : Array Criterion) (links : Array TraceLink) : Array Criterion :=
  criteria.filter fun c => c.level == .proved && links.all (·.criterion != c.fullName)

-- kukw: implements TRACE_003; follows CriterionLinks.withoutProperty
/--
The criteria among `criteria` at `modelChecked` to which none of `links` links
a property of a Veil model inside its model, in the order of `criteria`.
-/
def criteriaWithoutProperty (criteria : Array Criterion) (links : Array TraceLink) : Array Criterion :=
  criteria.filter fun c =>
    c.level == .modelChecked && links.all fun l => l.criterion != c.fullName || linkedOf l != .property

-- kukw: implements TRACE_003; follows CriterionLinks.disallowed
/--
The links among `links` that the level of their criterion, among `criteria`,
does not allow, each with its criterion, in the order of `criteria` and then of
`links`.
-/
def disallowedLinks (criteria : Array Criterion) (links : Array TraceLink) : Array (Criterion × TraceLink) :=
  criteria.flatMap fun c =>
    (links.filter fun l => l.criterion == c.fullName && !allows c.level (linkedOf l)).map (c, ·)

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
  deriving Repr, Inhabited

/-- Whether the check passed: it found nothing in the links of the specs, and the check of the comments passed. -/
def Result.isOk (result : Result) : Bool :=
  result.unlinked.isEmpty && result.withoutProperty.isEmpty && result.disallowed.isEmpty &&
    result.comments.isOk

-- kukw: implements TRACE_003, TRACE_005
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
    disallowed := disallowedLinks all links
    comments := TraceCommentCheck.check env files }

-- kukw: implements TRACE_003
/-- The line of the report for the link `link` to the criterion `c`, which its level does not allow. -/
def disallowedMessage (c : Criterion) (link : TraceLink) : String :=
  let decl := privateToUserName link.decl
  let outside := match link.outsideModel with
    | some model => s!", declared in Veil model {privateToUserName model}, outside the model"
    | none => ""
  match c.level with
  | .modelChecked =>
    s!"error: {c.fullName} is at modelChecked, but it links {decl}{outside}, which is not a declaration of a Veil model linked inside that model"
  | _ =>
    match link.outsideModel with
    | some _ =>
      s!"error: {c.fullName} is at proved, but it links {decl}{outside}: a property (an invariant or a safety property) is a proof only when it is linked inside its model, after `#gen_theorems`"
    | none =>
      s!"error: {c.fullName} is at proved, but it links {decl}, which is neither a theorem nor a property of a Veil model linked inside its model"

/-- `n` criteria, with the noun in the singular when `n` is 1. -/
private def criteriaCount (n : Nat) : String :=
  s!"{n} {if n == 1 then "criterion" else "criteria"}"

-- kukw: implements TRACE_003, TRACE_005
/-- The report of `result`, in lines of text: that of the links of the specs, then that of the comments. -/
def Result.report (result : Result) : String := Id.run do
  let mut lines := #[s!"Checked the links to {criteriaCount result.provedCount} at proved and {criteriaCount result.modelCheckedCount} at modelChecked."]
  for c in result.unlinked do
    lines := lines.push s!"error: {c.fullName} is at proved, but no spec links to it with `formalizes`"
  for c in result.withoutProperty do
    lines := lines.push s!"error: {c.fullName} is at modelChecked, but no property of a Veil model is linked to it inside its model"
  for (c, link) in result.disallowed do
    lines := lines.push (disallowedMessage c link)
  lines := lines ++ result.comments.lines
  if result.isOk then
    lines := lines.push "No problems found."
  return "\n".intercalate lines.toList ++ "\n"

end Kukw.LinkCheck

end
