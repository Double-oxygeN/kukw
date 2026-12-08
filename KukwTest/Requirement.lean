module

public import Kukw.Requirement
meta import Kukw.Requirement

/-!
Tests for the `requirement_area`, `requirement` and `withdrawn_requirement` commands.
The area and the requirements are fictional.
-/

open Kukw

/-- A fictional area for tests. -/
requirement_area TEST

/-- Kukw shall do something
that takes two lines to state. -/
requirement TEST_001 where
  title := "An example"
  formalLevel := .modelChecked
  acceptance := [
    "Something is done.",
    "Nothing else is done."
  ]

/-- Kukw shall do something else. -/
requirement TEST_1000 where
  title := "A requirement with a four-digit number"
  formalLevel := .none

-- The fields are filled in from the declaration.
#guard TEST_001.id == `TEST_001
#guard TEST_001.statement == "Kukw shall do something\nthat takes two lines to state."
#guard TEST_001.title == "An example"
#guard TEST_001.formalLevel == .modelChecked
#guard TEST_001.acceptance == ["Something is done.", "Nothing else is done."]
#guard TEST_1000.acceptance == []

-- The area is declared with its description.
#guard RequirementArea.TEST.name == `TEST
#guard RequirementArea.TEST.description == "A fictional area for tests."

-- The area and the requirements are registered.
run_cmd do
  let env ← Lean.getEnv
  unless (requirementAreas env).contains `TEST do
    Lean.throwError "area TEST is not registered"
  for id in [`TEST_001, `TEST_1000] do
    unless (requirementIds env).contains id do
      Lean.throwError m!"requirement {id} is not registered"

-- The formal level decided for each requirement is recorded.
run_cmd do
  let levels := requirementFormalLevels (← Lean.getEnv)
  unless levels.find? `TEST_001 == some .modelChecked && levels.find? `TEST_1000 == some .none do
    Lean.throwError m!"the formal levels are not recorded: {repr levels.toList}"

-- The area and the requirements are public, with their values exposed, so that
-- other modules, such as specs, can refer to them and read them.
run_cmd do
  let env := (← Lean.getEnv).setExporting true
  for id in [`Kukw.RequirementArea.TEST, `TEST_001, `TEST_1000] do
    let some info := env.find? id
      | Lean.throwError m!"declaration {id} is not public"
    unless info.hasValue do
      Lean.throwError m!"the value of declaration {id} is not exposed"

-- ID parsing.
#guard splitRequirementId? "CORE_001" == some ("CORE", "001")
#guard splitRequirementId? "A2_1234" == some ("A2", "1234")
#guard splitRequirementId? "CORE_01" == none
#guard splitRequirementId? "CORE_000" == none
#guard splitRequirementId? "CORE_0001" == none
#guard splitRequirementId? "CORE_01000" == none
#guard splitRequirementId? "Core_001" == none
#guard splitRequirementId? "CORE_00a" == none
#guard splitRequirementId? "CORE_X_001" == none
#guard splitRequirementId? "_001" == none
#guard splitRequirementId? "2CORE_001" == none

/-- error: requirement area 'TEST' is already declared -/
#guard_msgs in
/-- Declared twice. -/
requirement_area TEST

/-- error: invalid area prefix 'Test': use an upper-case letter followed by upper-case letters and digits, such as CORE -/
#guard_msgs in
/-- Not upper case. -/
requirement_area Test

/-- error: invalid requirement ID 'TEST_01': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Too few digits. -/
requirement TEST_01 where
  title := "x"
  formalLevel := .none

/-- error: invalid requirement ID 'TEST_0002': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Padded to more than three digits. -/
requirement TEST_0002 where
  title := "x"
  formalLevel := .none

/-- error: a requirement needs its statement in the doc comment -/
#guard_msgs in
/--   -/
requirement TEST_002 where
  title := "x"
  formalLevel := .none

/-- error: invalid requirement ID 'Foo.TEST_002': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Not atomic. -/
requirement Foo.TEST_002 where
  title := "x"
  formalLevel := .none

/-- error: requirement area 'NOPE' is not declared: declare it with `requirement_area NOPE` -/
#guard_msgs in
/-- Undeclared area. -/
requirement NOPE_001 where
  title := "x"
  formalLevel := .none

/-- error: requirement 'TEST_001' is already declared -/
#guard_msgs in
/-- Declared twice. -/
requirement TEST_001 where
  title := "x"
  formalLevel := .none

/-- error: a requirement does not take local definitions -/
#guard_msgs in
/-- With local definitions. -/
requirement TEST_002 where
  title := x
  formalLevel := .none
where
  x := "x"

-- A missing field is an error.
/--
error: Fields missing: `formalLevel`
-/
#guard_msgs in
/-- Missing the formal level. -/
requirement TEST_003 where
  title := "x"

/-- A formal level that Lean cannot reduce to one of its values. -/
public opaque unknownLevel : FormalLevel

/-- error: the formal level of requirement 'TEST_004' is not a constant: write it as `.none`, `.specified`, `.modelChecked` or `.proved` -/
#guard_msgs in
/-- Kukw shall do something at a formal level that cannot be read. -/
requirement TEST_004 where
  title := "An unknown formal level"
  formalLevel := unknownLevel

/-! ## Withdrawn requirements -/

-- kukw: tests REQ_002
/-- Replaced by TEST_001. This ID was never declared, and withdrawing it uses up its number. -/
withdrawn_requirement TEST_005

-- kukw: tests REQ_002
-- The withdrawal records the ID and the reason.
#guard TEST_005.id == `TEST_005
#guard TEST_005.reason == "Replaced by TEST_001. This ID was never declared, and withdrawing it uses up its number."

-- kukw: tests REQ_002
-- The withdrawn ID is registered, and it is not a requirement.
run_cmd do
  let env ← Lean.getEnv
  unless (withdrawnRequirementIds env).contains `TEST_005 do
    Lean.throwError "TEST_005 is not registered as withdrawn"
  if (requirementIds env).contains `TEST_005 then
    Lean.throwError "TEST_005 is registered as a requirement"

-- kukw: tests REQ_002
/-- error: requirement 'TEST_005' is withdrawn: its ID is never declared again -/
#guard_msgs in
/-- Kukw shall do something with a withdrawn ID. -/
requirement TEST_005 where
  title := "x"
  formalLevel := .none

-- kukw: tests REQ_002
/-- error: requirement 'TEST_005' is already withdrawn -/
#guard_msgs in
/-- Withdrawn twice. -/
withdrawn_requirement TEST_005

-- kukw: tests REQ_002
/-- error: requirement 'TEST_001' is declared: replace its declaration with the withdrawal -/
#guard_msgs in
/-- Withdrawn while it is still declared. -/
withdrawn_requirement TEST_001

-- kukw: tests REQ_002
/-- error: a withdrawn requirement needs the reason in the doc comment -/
#guard_msgs in
/--   -/
withdrawn_requirement TEST_006

-- kukw: tests REQ_002
/-- error: requirement area 'NOPE' is not declared: declare it with `requirement_area NOPE` -/
#guard_msgs in
/-- Undeclared area. -/
withdrawn_requirement NOPE_001

-- kukw: tests REQ_002
/-- error: invalid requirement ID 'TEST_06': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Not in the form of an ID. -/
withdrawn_requirement TEST_06
