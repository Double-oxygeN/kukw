module

public import Lean
public import Kukw.Requirement.Basic

/-!
# The next ID of a requirement area

The ID to give to the next requirement of an area, which `kukw next-id` prints:
the prefix of the area, an underscore, and the number after the highest number
used in the area, counting the withdrawn IDs, padded with zeros to three digits.
-/

public section

namespace Kukw.NextId

open Lean

-- kukw: follows RequirementIdText.nextNumber, RequirementIds.show_next
/-- The number of the next ID of an area whose IDs have the numbers `used`: the highest plus one, or `1`. -/
def nextNumber (used : List Nat) : Nat :=
  used.foldr max 0 + 1

-- kukw: follows RequirementIdText.numberText
/-- The number of an ID as text: its decimal digits, padded with leading zeros to three, such as `001` or `1000`. -/
def numberText (n : Nat) : String :=
  .ofList (List.replicate (3 - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n)

-- kukw: follows RequirementIdText.idText
/-- An ID as text: the prefix of its area, an underscore and its number, such as `REQ_001`. -/
def idText (area : AreaPrefix) (n : Nat) : String :=
  area.text ++ "_" ++ numberText n

-- kukw: end
/-- The numbers of the IDs of the area `area` that are in use in `env`. -/
def usedNumbers (env : Environment) (area : AreaPrefix) : List Nat :=
  (usedIds env).toList.filterMap fun id =>
    match splitRequirementId? id.toString with
    | some (other, number) => if other == area then some number.toNat! else none
    | none => none

-- kukw: follows RequirementIds.show_next
/--
The next ID of the area `area`, after the IDs that are declared or withdrawn in
`env`, or an error message if the area is not declared there.
-/
def nextId (env : Environment) (area : String) : Except String String :=
  match (AreaPrefix.read? area).filter fun p => (requirementAreas env).contains p.name with
  | some p => .ok (idText p (nextNumber (usedNumbers env p)))
  | none => .error s!"requirement area '{area}' is not declared in the modules that the root module imports"

end Kukw.NextId

end
