module

public import Veil
public import Kukw.FollowedDeclarations
meta import Kukw.FollowedDeclarations
meta import Veil

/-!
Tests for `Kukw.FollowedDeclarations`.

The declarations that a link lets code follow, and the words of its claim, are found
among the declarations of this module, as if it were the formal base. What the text of a
claim writes is tested in `KukwTest/TraceLink.lean`. How `kukw check-links` uses them in a
project is tested in `scripts/test-trace-comments.py`.
-/

open Lean Elab Command Kukw Kukw.FollowedDeclarations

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

enum mode = { waiting, running }

individual flag : Bool
individual current : mode
immutable individual limit : Bool

#gen_state

ghost relation is_set := flag = true
ghost relation other := flag = false

after_init {
  flag := false
  current := waiting
}

action set_flag {
  flag := true
}

action keep {
  pure ()
}

assumption [bounded] limit = limit

safety [flag_bool] is_set ∨ flag = false
safety [some_mode] is_set ∨ ¬ is_set ∨ current = running
trusted invariant [kept] flag = true ∨ flag = false

#guard_msgs (drop warning) in
#gen_spec

temporal (only := verify) [set_or_not] □ ⌜ is_set ∨ flag = false ⌝

end FollowModel

end

/-- What a link of `decl`, which is `linked`, whose claim names `names` and writes `written`, lets code follow among the declarations of this module. -/
meta def followable (decl : Name) (linked : Linked) (names : Array Name) (written : Array Name := #[]) :
    CommandElabM Followable := do
  let env ← getEnv
  let link : TraceLink := { requirementId := `FOLLOW_001, criterion := `FOLLOW_001.a, decl, linked, names, written }
  let isOwn (name : Name) := (env.getModuleIdxFor? name).isNone
  return (ofLinks env #[link] isOwn)[0]!

/-- The names in `set` in their order. -/
meta def sorted (set : NameSet) : Array Name :=
  set.toArray.qsort Name.lt

/-- Fails when `found` are not the names `expected`, in any order. -/
meta def expectNames (found : NameSet) (expected : Array Name) : CommandElabM Unit := do
  unless sorted found == expected.qsort Name.lt do
    throwError "found {sorted found}, not {expected.qsort Name.lt}"

/-- What the proposition of the theorem `decl` names. -/
meta def namesOfTheorem (decl : Name) : CommandElabM (Array Name) := do
  return statedNames (← getConstInfo decl).type

-- A theorem lets code follow the definitions, the predicates and the types that its
-- proposition names, and those that they use, such as `double` and `half`, also in the
-- constraint of a type, and the type of a field, but no field, no constructor and no
-- theorem.
-- kukw: tests TRACE_005.followed_declarations, TRACE_005.not_followed
run_cmd do
  let names ← namesOfTheorem `FollowTest.claim
  let expected := #[`FollowTest.Box, `FollowTest.Small, `FollowTest.double, `FollowTest.quadruple, `FollowTest.isBig,
    `FollowTest.half, `FollowTest.Halves, `FollowTest.isSmall]
  let all (linked : Linked) (names : Array Name) : CommandElabM NameSet := return (← followable `FollowTest.claim linked names).all
  expectNames (← all .theorem names) expected
  expectNames (← all .modelTheorem names) expected
  expectNames (← all .theorem #[`FollowTest.quadruple]) #[`FollowTest.Box, `FollowTest.double, `FollowTest.quadruple]
  expectNames (← all .theorem #[`FollowTest.Even]) #[`FollowTest.Even, `FollowTest.isEven]
  expectNames (← all .theorem #[`FollowTest.Box.value, `FollowTest.Box.mk, `FollowTest.claim]) #[`FollowTest.Box]

-- The words are the declarations that the proposition both names and writes, in the
-- order in which it writes them, each once, a field and a constructor as their type.
-- One that represents a term is a word itself, but does not show that the criterion is
-- implemented. What is not of the formal base is none, and neither is a theorem.
-- kukw: tests TRACE_007.written_words
run_cmd do
  let names := #[`Nat, `FollowTest.claim, `FollowTest.Box.mk, `FollowTest.Small, `FollowTest.quadruple, `FollowTest.isBig]
  let words (written : Array Name) : CommandElabM (Array Name) :=
    return (← followable `FollowTest.claim .theorem names written).words
  for (written, expected) in [
      (#[`FollowTest.isBig, `Nat, `FollowTest.Box.value, `FollowTest.quadruple, `FollowTest.Box, `FollowTest.isBig],
        #[`FollowTest.isBig, `FollowTest.Box, `FollowTest.quadruple]),
      (#[`FollowTest.unrelated, `FollowTest.Small], #[`FollowTest.Small]),
      (#[`FollowTest.claim, `FollowTest.isBig], #[`FollowTest.isBig]), (#[], #[])] do
    unless (← words written) == expected do
      throwError "found {← words written}, not {expected}"
  let env ← getEnv
  for (part, other) in [(`FollowTest.Box.value, `FollowTest.Box.mk), (`FollowTest.Box.mk, `FollowTest.Box.value)] do
    setEnv (specLinkExt.addEntry env (.term { term := `test_part, decl := part }))
    let found ← followable `FollowTest.claim .theorem names #[part, `FollowTest.isBig, other, part]
    unless found.words == #[part, `FollowTest.isBig, `FollowTest.Box] do throwError "found {found.words}"
    expectNames found.shows #[`FollowTest.isBig]
    -- The proposition has to name the type.
    let found ← followable `FollowTest.claim .theorem #[`FollowTest.isBig] #[part]
    unless found.words.isEmpty do throwError "found {found.words}"
  setEnv env

-- The predicates and the functions among the words show that the criterion is
-- implemented, and not a type, what the text does not write, or what only another
-- definition uses, such as `double` of `quadruple`.
-- kukw: tests TRACE_007.shows_implementation
run_cmd do
  let names ← namesOfTheorem `FollowTest.claim
  for linked in [Linked.theorem, .modelTheorem] do
    let shows (names written : Array Name) : CommandElabM NameSet := return (← followable `FollowTest.claim linked names written).shows
    expectNames (← shows names #[`FollowTest.Box, `FollowTest.isBig, `FollowTest.Halves, `FollowTest.Small, `FollowTest.half])
      #[`FollowTest.isBig, `FollowTest.Halves, `FollowTest.half]
    expectNames (← shows #[`FollowTest.quadruple, `FollowTest.isBig] #[`FollowTest.quadruple]) #[`FollowTest.quadruple]
    expectNames (← shows names #[`FollowTest.Box.value, `FollowTest.Small]) #[]

-- A property and a temporal property of a Veil model let code follow what they
-- name, and the actions, the initializer and the components of their model, by their
-- names below the model, but not the property itself, an assumption or a trusted
-- invariant, no other ghost relation, and nothing that Veil makes for the state, the
-- theory or an `enum`.
-- kukw: tests TRACE_005.followed_declarations, TRACE_005.followed_model, TRACE_005.component_name, TRACE_005.not_followed
run_cmd do
  let env := (← getEnv).setExporting false
  let expected := #[`FollowModel.is_set, `FollowModel.set_flag, `FollowModel.keep, `FollowModel.initializer, `FollowModel.flag, `FollowModel.current, `FollowModel.limit]
  for (decl, linked) in [(`FollowModel.flag_bool, Linked.property #[]), (`FollowModel.some_mode, .property #[]), (`FollowModel.set_or_not, .temporal #[] #[])] do
    let some value := (env.find? decl).bind (·.value?) | throwError "{decl} has no value"
    expectNames (← followable decl linked (statedNames value `FollowModel)).all expected

-- The words of a property are the ghost relations, the components and the actions that
-- it writes. When it writes no action, every action of its model shows that the criterion
-- is implemented, but not what initializes the model, and otherwise only those that it
-- writes. A component of the state shows nothing. A value of an `enum` is no word,
-- because only Veil names what it is a part of.
-- kukw: tests TRACE_007.written_words, TRACE_007.shows_implementation
run_cmd do
  for (decl, linked) in [(`FollowModel.flag_bool, Linked.property #[]), (`FollowModel.set_or_not, .temporal #[] #[])] do
    let invariant := #[`FollowModel.is_set, `FollowModel.flag]
    let found ← followable decl linked invariant invariant
    unless found.words == invariant do throwError "found {found.words}"
    expectNames found.shows #[`FollowModel.is_set, `FollowModel.set_flag, `FollowModel.keep]
    let step := #[`FollowModel.keep, `FollowModel.flag]
    let found ← followable decl linked step step
    unless found.words == step do throwError "found {found.words}"
    expectNames found.shows #[`FollowModel.keep]
  let names := #[`FollowModel.is_set, `FollowModel.current, `FollowModel.mode_EnumClass.running]
  let env := (← getEnv).setExporting false
  let some value := (env.find? `FollowModel.some_mode).bind (·.value?) | throwError "no value"
  unless (statedNames value `FollowModel).contains `FollowModel.mode_EnumClass.running do throwError "the value is not named"
  let found ← followable `FollowModel.some_mode (.property #[]) names names
  unless found.words == #[`FollowModel.is_set, `FollowModel.current] do throwError "found {found.words}"
  for name in [Veil.Name.toEnumClass `FollowModel.mode, Veil.Name.toEnumConcreteTypeName `FollowModel.mode, `FollowModel.State, `FollowModel.Theory] do
    unless env.contains name && isVeilInternal env name do throwError "{name} is not seen to be made by Veil"
  unless Veil.initializerName == veilInitializerName do throwError "Veil names the initializer {Veil.initializerName}"

-- An action that is linked to a criterion is followed itself, but not a property that
-- is no claim of the criterion, and no assumption or trusted invariant. It states no
-- proposition, so it does not show that the criterion is implemented.
-- kukw: tests TRACE_005.followed_model, TRACE_005.not_followed, TRACE_007.shows_implementation
run_cmd do
  let linked (decl : Name) : CommandElabM Followable := followable decl .modelDeclaration #[]
  expectNames (← linked `FollowModel.keep).all #[`FollowModel.keep]
  expectNames (← linked `FollowModel.keep).shows #[]
  for decl in [`FollowModel.flag_bool, `FollowModel.kept, `FollowModel.bounded, `FollowModel.set_or_not] do
    expectNames (← linked decl).all #[]
