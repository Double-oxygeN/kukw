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

-- kukw: implements REQ_001.shows_next; follows RequirementIdText.lt_nextNumber, RequirementIdText.nextNumber_le, RequirementIdText.nextNumber_nil
/-- The number of the next ID of an area whose IDs have the numbers `used`: the highest plus one, or `1`. -/
def nextNumber (used : List Nat) : Nat :=
  used.foldr max 0 + 1

-- kukw: implements REQ_004.accepts_id; follows RequirementIdText.length_numberText_of_lt, RequirementIdText.numberText_of_le
/-- The number of an ID as text: its decimal digits, padded with leading zeros to three, such as `001` or `1000`. -/
def numberText (n : Nat) : String :=
  .ofList (List.replicate (3 - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n)

-- kukw: implements REQ_004.accepts_id; follows RequirementIdText.readId_idText
/-- An ID as text: the prefix of its area, an underscore and its number, such as `REQ_001`. -/
def idText (area : String) (n : Nat) : String :=
  area ++ "_" ++ numberText n

-- kukw: implements used_id; follows RequirementIds.declared, RequirementIds.withdrawn
/--
The numbers of the IDs of the area `area` that are declared or withdrawn in `env`.
-/
def usedNumbers (env : Environment) (area : String) : List Nat :=
  ((requirementIds env).toList ++ (withdrawnRequirementIds env).toList).filterMap fun id =>
    match splitRequirementId? id.toString with
    | some (prefix_, number) => if prefix_ == area then some number.toNat! else none
    | none => none

-- kukw: implements REQ_001.shows_next, REQ_001.fresh, REQ_001.undeclared_no_id; follows RequirementIds.next_id_above_used, RequirementIds.next_id_least, RequirementIds.next_id_unused, RequirementIds.next_id_in_declared_area
/--
The next ID of the area `area` among the requirements declared and withdrawn in
`env`, or an error message if the area is not declared there.
-/
def nextId (env : Environment) (area : String) : Except String String :=
  if isValidAreaPrefix area && (requirementAreas env).contains (.mkSimple area) then
    .ok (idText area (nextNumber (usedNumbers env area)))
  else
    .error s!"requirement area '{area}' is not declared in the modules that the root module imports"

end Kukw.NextId

end
