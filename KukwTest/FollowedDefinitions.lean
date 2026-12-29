module

public import Veil
public import Kukw.FollowedDefinitions
meta import Kukw.FollowedDefinitions
meta import Veil

/-!
Tests for `Kukw.FollowedDefinitions`.

The definitions that a link lets code follow are found among the declarations of
this module, as if it were the formal base. How `kukw check-links` uses them in a
project is tested in `scripts/test-trace-comments.py`.
-/

open Lean Elab Command Kukw Kukw.FollowedDefinitions

public section

namespace FollowTest

/-- A type. -/
structure Box where
  /-- A field. -/
  value : Nat

/-- A predicate that only the constraint of `Small` uses. -/
def isSmall (n : Nat) : Prop := n < 3

/-- A type with a constraint, which uses `isSmall`. -/
abbrev Small := { n : Nat // isSmall n }

/-- A predicate that only a field of `Even` uses. -/
def isEven (n : Nat) : Prop := n % 2 = 0

/-- A structure with a constraint, which uses `isEven`. -/
structure Even where
  /-- A field. -/
  value : Nat
  /-- The constraint. -/
  even : isEven value

/-- A definition that only `quadruple` uses. -/
def double (n : Nat) : Nat := n + n

/-- A definition that a claim names. -/
def quadruple (b : Box) : Nat := double (double b.value)

/-- A predicate that a claim names. -/
def isBig (n : Small) : Prop := 1 < n.1

/-- A definition that `Halves` uses. -/
def half (n : Nat) : Nat := n / 2

/-- An inductive predicate that a claim names, which uses `half`. -/
inductive Halves : Nat → Nat → Prop
  | intro (n : Nat) : Halves n (half n)

/-- A definition that no claim uses. -/
def unrelated : Nat := 1

theorem claim (b : Box) (n : Small) (_ : isBig n) : quadruple b = double (double b.value) ∧ Halves n.1 (half n.1) :=
  ⟨rfl, .intro _⟩

end FollowTest

veil module FollowModel

individual flag : Bool

#gen_state

ghost relation is_set := flag = true
ghost relation other := flag = false

after_init {
  flag := false
}

action set_flag {
  flag := true
}

action keep {
  pure ()
}

safety [flag_bool] is_set ∨ flag = false
trusted invariant [kept] flag = true ∨ flag = false

#guard_msgs (drop warning) in
#gen_spec

temporal (only := verify) [set_or_not] □ ⌜ is_set ∨ flag = false ⌝

end FollowModel

end

/-- The names of the definitions among the declarations of this module that a link of `decl`, which is `linked` and names `names`, lets code follow, or, with `own`, those that show that its criterion is implemented. -/
meta def followed (decl : Name) (linked : Linked) (names : Array Name) (own : Bool := false) :
    CommandElabM (Array Name) := do
  let env ← getEnv
  let link : TraceLink := { requirementId := `FOLLOW_001, criterion := `FOLLOW_001.a, decl, linked, names }
  let isOwn (name : Name) := (env.getModuleIdxFor? name).isNone
  let found := (ofLinks env #[link] isOwn).flatMap fun f => (if own then f.own else f.all).toArray
  -- Veil defines helpers for the components of the state, which nothing is told about here.
  return (found.filter fun name => !(`FollowModel.State).isPrefixOf name && !(`FollowModel.Theory).isPrefixOf name).qsort Name.lt

/-- Fails when `found` are not the names `expected`. -/
meta def expectNames (found expected : Array Name) : CommandElabM Unit := do
  unless found == expected.qsort Name.lt do
    throwError "found {found}, not {expected.qsort Name.lt}"

/-- What the proposition of the theorem `decl` names. -/
meta def namesOfTheorem (decl : Name) : CommandElabM (Array Name) := do
  return statedNames (← getConstInfo decl).type

-- A theorem lets code follow the definitions and the predicates that its
-- proposition names, and those that they use, such as `double` and `half`, also in the
-- constraint of a type, but no type, no field, no constructor and no theorem.
-- kukw: tests TRACE_005.followed_definitions, TRACE_005.not_followed
run_cmd do
  let names ← namesOfTheorem `FollowTest.claim
  let expected := #[`FollowTest.double, `FollowTest.quadruple, `FollowTest.isBig, `FollowTest.half, `FollowTest.Halves, `FollowTest.isSmall]
  expectNames (← followed `FollowTest.claim .theorem names) expected
  expectNames (← followed `FollowTest.claim .modelTheorem names) expected
  expectNames (← followed `FollowTest.claim .theorem #[`FollowTest.quadruple]) #[`FollowTest.double, `FollowTest.quadruple]
  expectNames (← followed `FollowTest.claim .theorem #[`FollowTest.Even]) #[`FollowTest.isEven]
  expectNames (← followed `FollowTest.claim .theorem #[`FollowTest.Box, `FollowTest.Box.value, `FollowTest.claim]) #[]

-- Those that the proposition names itself show that the criterion is implemented, and
-- not `double` or `isSmall`, when only `quadruple` and a type that it names use them.
-- kukw: tests TRACE_007.own_definitions
run_cmd do
  let names ← namesOfTheorem `FollowTest.claim
  for linked in [Linked.theorem, .modelTheorem] do
    expectNames (← followed `FollowTest.claim linked names true) (names.filter fun name =>
      #[`FollowTest.double, `FollowTest.quadruple, `FollowTest.isBig, `FollowTest.half, `FollowTest.Halves, `FollowTest.isSmall].contains name)
  expectNames (← followed `FollowTest.claim .theorem #[`FollowTest.quadruple, `FollowTest.Small] true) #[`FollowTest.quadruple]

-- A property and a temporal property of a Veil model let code follow what they
-- name, and the actions and the initializer of their model, but not the property
-- itself, and no other ghost relation.
-- kukw: tests TRACE_005.followed_definitions, TRACE_005.followed_model, TRACE_005.not_followed, TRACE_007.own_definitions
run_cmd do
  let env := (← getEnv).setExporting false
  let expected := #[`FollowModel.is_set, `FollowModel.set_flag, `FollowModel.keep, `FollowModel.initializer]
  for (decl, linked) in [(`FollowModel.flag_bool, Linked.property #[]), (`FollowModel.set_or_not, .temporal #[] #[])] do
    let some value := (env.find? decl).bind (·.value?) | throwError "{decl} has no value"
    expectNames (← followed decl linked (statedNames value `FollowModel)) expected
    expectNames (← followed decl linked (statedNames value `FollowModel) true) expected

-- An action that is linked to a criterion is followed itself, but not a property that
-- is no claim of the criterion, and not a trusted invariant.
-- kukw: tests TRACE_005.followed_model, TRACE_005.not_followed, TRACE_007.own_definitions
run_cmd do
  expectNames (← followed `FollowModel.keep .modelDeclaration #[]) #[`FollowModel.keep]
  expectNames (← followed `FollowModel.keep .modelDeclaration #[] true) #[`FollowModel.keep]
  expectNames (← followed `FollowModel.flag_bool .modelDeclaration #[]) #[]
  expectNames (← followed `FollowModel.kept .modelDeclaration #[]) #[]
