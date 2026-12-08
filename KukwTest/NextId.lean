module

public import Kukw.NextId
public import Kukw.Requirement
meta import Kukw.NextId
meta import Kukw.Requirement

/-!
Tests for `Kukw.NextId`.

The functions are tested against the spec of the text of IDs,
`RequirementIdText` in the formal package: each group of tests checks the claim
of one theorem of the spec with representative values. The areas and the
requirements are fictional.
-/

open Kukw Kukw.NextId

/-! ## The next number -/

-- kukw: tests REQ_001
-- `lt_nextNumber`: the next number is greater than every number used.
#guard [3, 1, 2].all (· < nextNumber [3, 1, 2])
#guard [999].all (· < nextNumber [999])

-- kukw: tests REQ_001
-- `nextNumber_le`: the next number is the least number from `1` greater than
-- every number used, so gaps are not filled.
#guard nextNumber [1, 2, 5] == 6
#guard nextNumber [5] == 6
#guard nextNumber [999] == 1000

-- kukw: tests REQ_001
-- `nextNumber_nil`: with no number used, the next number is `1`.
#guard nextNumber [] == 1

/-! ## The text of a number -/

-- kukw: tests REQ_001
-- `isDigit_of_mem_numberText`: the text of a number has only decimal digits.
#guard [0, 1, 42, 999, 1000, 12345].all fun n => (numberText n).all Char.isDigit

-- kukw: tests REQ_001
-- `ofDigitChars_numberText`: the digits read back as the number, so the zeros are leading.
#guard [1, 7, 20, 42, 100, 999, 1000, 12345].all fun n => (numberText n).toNat! == n

-- kukw: tests REQ_001
-- `numberText_injective`: different numbers have different texts.
#guard numberText 7 != numberText 70 && numberText 70 != numberText 700
#guard numberText 2 != numberText 20

-- kukw: tests REQ_001
-- `length_numberText_of_lt`: a number below `1000` is written with exactly three digits.
#guard [1, 9, 10, 99, 100, 999].all fun n => (numberText n).length == 3

-- kukw: tests REQ_001
-- `numberText_of_le`: a number from `100` is written as its decimal digits.
#guard [100, 999, 1000, 12345].all fun n => numberText n == toString n

-- kukw: tests REQ_001
-- `numberText_one`, `numberText_999`, `numberText_1000`.
#guard numberText 1 == "001"
#guard numberText 999 == "999"
#guard numberText 1000 == "1000"

/-! ## IDs -/

-- kukw: tests REQ_001
-- `idText_nextNumber_nil`: the first ID of an area is numbered `001`.
#guard idText "REQ" (nextNumber []) == "REQ_001"

-- kukw: tests REQ_001
-- `idText_injective`: different numbers of the same area give different IDs.
#guard idText "REQ" 1 != idText "REQ" 10

/-! ## The next ID of an area in an environment -/

/-- A fictional area with requirements, a gap and a withdrawal. -/
requirement_area NEXT

/-- Kukw shall do one thing. -/
requirement NEXT_001 where
  title := "One"
  formalLevel := .none

/-- Kukw shall do another thing. -/
requirement NEXT_002 where
  title := "Two"
  formalLevel := .none

/-- Withdrawn for the tests: its number is the highest of the area. -/
withdrawn_requirement NEXT_005

/-- A fictional area without requirements. -/
requirement_area EMPTY

-- kukw: tests REQ_001, REQ_002
-- The next ID counts the withdrawn ID and does not fill the gap.
run_cmd do
  let env ← Lean.getEnv
  match nextId env "NEXT" with
  | .ok id => unless id == "NEXT_006" do Lean.throwError m!"the next ID of NEXT is {id}"
  | .error e => Lean.throwError m!"the next ID of NEXT is an error: {e}"

-- kukw: tests REQ_001
-- An area without requirements starts at `001`.
run_cmd do
  let env ← Lean.getEnv
  match nextId env "EMPTY" with
  | .ok id => unless id == "EMPTY_001" do Lean.throwError m!"the next ID of EMPTY is {id}"
  | .error e => Lean.throwError m!"the next ID of EMPTY is an error: {e}"

-- kukw: tests REQ_001
-- An area that is not declared, or that is not a valid prefix, is an error.
run_cmd do
  let env ← Lean.getEnv
  for area in ["NOPE", "next", ""] do
    unless nextId env area matches .error _ do
      Lean.throwError m!"the area '{area}' is accepted"
