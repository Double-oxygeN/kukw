module

public import Kukw.NextId
public import Kukw.Requirement
meta import Kukw.NextId
meta import Kukw.Requirement

/-!
Tests for `Kukw.NextId`.

The functions are tested against the specs in the formal base: each test
checks the claims of the theorems and properties that its `kukw:` comment names
after `checks`, with representative values. The areas and the requirements are
fictional.
-/

open Kukw Kukw.NextId

/-! ## The next number -/

-- The next number is greater than every number used.
-- kukw: tests REQ_001.shows_next; checks RequirementIdText.lt_nextNumber
#guard [3, 1, 2].all (· < nextNumber [3, 1, 2]) && [999].all (· < nextNumber [999])

-- The next number is the least number from `1` greater than
-- every number used, so gaps are not filled.
-- kukw: tests REQ_001.shows_next; checks RequirementIdText.nextNumber_le
#guard nextNumber [1, 2, 5] == 6 && nextNumber [5] == 6 && nextNumber [999] == 1000

-- With no number used, the next number is `1`.
-- kukw: tests REQ_001.shows_next; checks RequirementIdText.nextNumber_nil
#guard nextNumber [] == 1

/-! ## The text of a number -/

-- The text of a number has only decimal digits.
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.isDigit_of_mem_numberText
#guard [0, 1, 42, 999, 1000, 12345].all fun n => (numberText n).all Char.isDigit

-- The digits read back as the number, so the zeros are leading.
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.ofDigitChars_numberText
#guard [1, 7, 20, 42, 100, 999, 1000, 12345].all fun n => (numberText n).toNat! == n

-- Different numbers have different texts.
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.numberText_injective
#guard numberText 7 != numberText 70 && numberText 70 != numberText 700 &&
  numberText 2 != numberText 20

-- A number below `1000` is written with exactly three digits.
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.length_numberText_of_lt
#guard [1, 9, 10, 99, 100, 999].all fun n => (numberText n).length == 3

-- A number from `100` is written as its decimal digits.
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.numberText_of_le
#guard [100, 999, 1000, 12345].all fun n => numberText n == toString n

-- The texts of `1`, `999` and `1000`.
-- kukw: tests REQ_001.shows_next, REQ_004.accepts_id; checks RequirementIdText.numberText_one, RequirementIdText.numberText_999, RequirementIdText.numberText_1000
#guard numberText 1 == "001" && numberText 999 == "999" && numberText 1000 == "1000"

/-! ## IDs -/

-- The first ID of an area is numbered `001`.
-- kukw: tests REQ_001.shows_next; checks RequirementIdText.idText_nextNumber_nil
#guard idText { text := "REQ" } (nextNumber []) == "REQ_001"

-- Different numbers of the same area give different IDs.
-- kukw: tests REQ_001.fresh; checks RequirementIdText.idText_injective
#guard idText { text := "REQ" } 1 != idText { text := "REQ" } 10

-- The ID shown for a number differs from every ID that is read as another area or
-- another number.
-- kukw: tests REQ_001.fresh; checks RequirementIdText.idText_ne_of_readId
#guard ["REQ_001", "REQ_1000", "REQ2_002", "A_002"].all fun s =>
  (splitRequirementId? s).isSome && idText { text := "REQ" } 2 != s

-- The requirement commands accept the ID that `kukw next-id` shows, and read it
-- as its area and its number.
-- kukw: tests REQ_004.accepts_id, REQ_001.shows_next; checks RequirementIdText.readId_idText
#guard [(1, "001"), (10, "010"), (999, "999"), (1000, "1000"), (12345, "12345")].all fun (n, text) =>
  splitRequirementId? (idText { text := "A2" } n) == some ({ text := "A2" }, text)

/-! ## The next ID of an area in an environment -/

/-- A fictional area with requirements, a gap and a withdrawal. -/
requirement_area NEXT

/-- Kukw shall do one thing. -/
requirement NEXT_001 where
  title := "One"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

/-- Kukw shall do another thing. -/
requirement NEXT_002 where
  title := "Two"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

/-- Withdrawn for the tests: its number is the highest of the area. -/
withdrawn_id NEXT_005

/-- A fictional area without requirements. -/
requirement_area EMPTY

-- The next ID counts the withdrawn ID and does not fill the gap.
-- kukw: tests REQ_001.shows_next, REQ_001.fresh; checks RequirementIds.next_id_above_used, RequirementIds.next_id_least, RequirementIds.next_id_unused
run_cmd do
  let env ← Lean.getEnv
  match nextId env "NEXT" with
  | .ok id => unless id == "NEXT_006" do Lean.throwError m!"the next ID of NEXT is {id}"
  | .error e => Lean.throwError m!"the next ID of NEXT is an error: {e}"

-- An area without requirements starts at `001`.
-- kukw: tests REQ_001.shows_next; checks RequirementIdText.idText_nextNumber_nil
run_cmd do
  let env ← Lean.getEnv
  match nextId env "EMPTY" with
  | .ok id => unless id == "EMPTY_001" do Lean.throwError m!"the next ID of EMPTY is {id}"
  | .error e => Lean.throwError m!"the next ID of EMPTY is an error: {e}"

-- An area that is not declared, or that is not a valid prefix, is an error.
-- kukw: tests REQ_001.undeclared_no_id; checks RequirementIds.next_id_in_declared_area
run_cmd do
  let env ← Lean.getEnv
  for area in ["NOPE", "next", ""] do
    unless nextId env area matches .error _ do
      Lean.throwError m!"the area '{area}' is accepted"
