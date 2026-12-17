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
-- kukw: tests REQ_003.declared
requirement TEST_001 where
  title := "An example"
  formalLevel := .modelChecked
  acceptance
    /-- Something is done. -/
    criterion it_is_done formalized
    /-- Nothing else is done,
    on two lines. -/
    criterion nothing_else tested "what is not done is at the boundary of the model"

/-- Kukw shall do something without formalizing it. -/
-- kukw: tests REQ_003.declared, REQ_003.marked
requirement TEST_007 where
  title := "A requirement that is not formalized"
  formalLevel := .none
  acceptance
    /-- Something is done. -/
    criterion it_is_done

/-- Kukw shall do something else. -/
requirement TEST_1000 where
  title := "A requirement with a four-digit number"
  formalLevel := .none

-- The fields are filled in from the declaration.
#guard TEST_001.id == `TEST_001
#guard TEST_001.statement == "Kukw shall do something\nthat takes two lines to state."
#guard TEST_001.title == "An example"
#guard TEST_001.formalLevel == .modelChecked
#guard TEST_1000.acceptance == []

-- Each criterion is declared as `<ID>.<name>`, with its statement and its mark,
-- and the requirement lists its criteria in order.
-- kukw: tests REQ_003.declared, REQ_003.marked
#guard TEST_001.it_is_done ==
  ({ requirementId := `TEST_001, name := `it_is_done, statement := "Something is done.", mark := some .formalized } : Criterion)
-- kukw: tests REQ_003.declared, REQ_003.marked
#guard TEST_001.nothing_else.statement == "Nothing else is done,\non two lines." &&
  TEST_001.nothing_else.mark == some (.tested "what is not done is at the boundary of the model")
-- kukw: tests REQ_003.declared, REQ_003.marked
#guard TEST_007.it_is_done.mark == none
-- kukw: tests REQ_003.declared
#guard TEST_001.acceptance == [TEST_001.it_is_done, TEST_001.nothing_else]
#guard TEST_001.it_is_done.fullName == `TEST_001.it_is_done

-- The criteria are recorded, so that the `kukw` command can read them.
-- kukw: tests REQ_003.readable
run_cmd do
  let recorded := (criteria (← Lean.getEnv)).filter (·.requirementId == `TEST_001)
  unless recorded == #[TEST_001.it_is_done, TEST_001.nothing_else] do
    Lean.throwError m!"the criteria of TEST_001 are not recorded: {repr recorded}"

-- The area is declared with its description.
-- kukw: tests REQ_004.declared
#guard RequirementArea.TEST.name == `TEST
-- kukw: tests REQ_004.declared
#guard RequirementArea.TEST.description == "A fictional area for tests."

-- The area is recorded with its description, so that the `kukw` command can read it.
-- kukw: tests REQ_004.readable
run_cmd do
  let recorded := (declaredRequirementAreas (← Lean.getEnv)).filter (·.name == `TEST)
  unless recorded.map (·.description) == #["A fictional area for tests."] do
    Lean.throwError m!"the area TEST is not recorded with its description: {repr recorded}"

-- The area and the requirements are registered.
-- kukw: tests REQ_004.readable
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
-- kukw: tests REQ_004.readable
run_cmd do
  let env := (← Lean.getEnv).setExporting true
  for id in [`Kukw.RequirementArea.TEST, `TEST_001, `TEST_1000, `TEST_001.it_is_done] do
    let some info := env.find? id
      | Lean.throwError m!"declaration {id} is not public"
    unless info.hasValue do
      Lean.throwError m!"the value of declaration {id} is not exposed"

-- The prefix of an area.
-- kukw: tests REQ_004.prefix_form; checks RequirementIdText.isAreaPrefix_iff
#guard isValidAreaPrefix "CORE" && isValidAreaPrefix "A2" && isValidAreaPrefix "Z" && isValidAreaPrefix "A0Z9"
-- kukw: tests REQ_004.prefix_form; checks RequirementIdText.isAreaPrefix_iff
#guard !isValidAreaPrefix "" && !isValidAreaPrefix "Core" && !isValidAreaPrefix "2CORE" &&
  !isValidAreaPrefix "CO_RE" && !isValidAreaPrefix "CO-RE" && !isValidAreaPrefix "ÄB" && !isValidAreaPrefix "AÄ"

-- ID parsing: an ID of the form is read as its area and its number.
-- kukw: tests REQ_004.id_form; checks RequirementIdText.readId_idText
#guard splitRequirementId? "CORE_001" == some ("CORE", "001")
-- kukw: tests REQ_004.id_form; checks RequirementIdText.readId_idText
#guard splitRequirementId? "A2_1234" == some ("A2", "1234")
-- Another text is not an ID.
-- kukw: tests REQ_004.id_form; checks RequirementIdText.idText_readId
#guard splitRequirementId? "CORE_01" == none && splitRequirementId? "CORE_000" == none &&
  splitRequirementId? "Core_001" == none && splitRequirementId? "CORE_00a" == none &&
  splitRequirementId? "CORE_X_001" == none && splitRequirementId? "_001" == none &&
  splitRequirementId? "2CORE_001" == none && splitRequirementId? "CORE001" == none
-- A number has one text: padding to more than three digits is not an ID.
-- kukw: tests REQ_004.one_text; checks RequirementIdText.readId_eq
#guard splitRequirementId? "CORE_0001" == none && splitRequirementId? "CORE_01000" == none

-- kukw: tests REQ_004.declared_once; checks RequirementIds.area_once
/-- error: requirement area 'TEST' is already declared -/
#guard_msgs in
/-- Declared twice. -/
requirement_area TEST

-- kukw: tests REQ_004.prefix_form
/-- error: invalid area prefix 'Test': use an upper-case letter from A to Z followed by such letters and digits 0 to 9, such as CORE -/
#guard_msgs in
/-- Not upper case. -/
requirement_area Test

-- kukw: tests REQ_004.prefix_form
/-- error: invalid area prefix 'Foo.TEST': use an upper-case letter from A to Z followed by such letters and digits 0 to 9, such as CORE -/
#guard_msgs in
/-- Not atomic. -/
requirement_area Foo.TEST

-- kukw: tests REQ_004.declared
/-- error: a requirement area needs its description in the doc comment -/
#guard_msgs in
requirement_area NODOC

-- kukw: tests REQ_004.declared
/-- error: a requirement area needs its description in the doc comment -/
#guard_msgs in
/--   -/
requirement_area EMPTY

-- A rejected area is not declared.
-- kukw: tests REQ_004.declared, REQ_004.prefix_form
run_cmd do
  let areas := requirementAreas (← Lean.getEnv)
  for area in [`NODOC, `EMPTY, `Test, `Foo.TEST] do
    if areas.contains area then
      Lean.throwError m!"the rejected area {area} is declared"

-- kukw: tests REQ_004.id_form
/-- error: invalid requirement ID 'TEST_01': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Too few digits. -/
requirement TEST_01 where
  title := "x"
  formalLevel := .none

-- kukw: tests REQ_004.id_form, REQ_004.one_text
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

/-- error: a requirement needs its statement in the doc comment -/
#guard_msgs in
requirement TEST_002 where
  title := "x"
  formalLevel := .none

-- kukw: tests REQ_004.id_form
/-- error: invalid requirement ID 'Foo.TEST_002': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Not atomic. -/
requirement Foo.TEST_002 where
  title := "x"
  formalLevel := .none

-- kukw: tests REQ_004.declared_area; checks RequirementIds.declared_in_area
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

/-! ## Acceptance criteria -/

-- kukw: tests REQ_003.unique_name
/-- error: criterion 'it_is_done' is already declared in requirement 'TEST_008' -/
#guard_msgs in
/-- Two criteria with one name. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .none
  acceptance
    /-- One. -/
    criterion it_is_done
    /-- Two. -/
    criterion it_is_done

-- A criterion is not named after a field of a requirement, whose projection
-- would hide it.
-- kukw: tests REQ_003.declared
/-- error: invalid criterion name 'title': it is the name of a field of a requirement -/
#guard_msgs in
/-- A criterion named after a field. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .none
  acceptance
    /-- One. -/
    criterion title

-- kukw: tests REQ_003.declared
/-- error: invalid criterion name 'a.b': the name of a criterion is one identifier, such as `prints_version` -/
#guard_msgs in
/-- A criterion with a dotted name. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .none
  acceptance
    /-- One. -/
    criterion a.b

-- kukw: tests REQ_003.declared
/-- error: a criterion needs its statement in the doc comment -/
#guard_msgs in
/-- A criterion without a statement. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .none
  acceptance
    /--  -/
    criterion it_is_done

-- kukw: tests REQ_003.declared
/-- error: a criterion needs its statement in the doc comment -/
#guard_msgs in
/-- A criterion without a doc comment. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .none
  acceptance
    /-- One. -/
    criterion it_is_done
    criterion nothing_else

-- kukw: tests REQ_003.marked
/--
error: criterion 'it_is_done' needs a mark: the formal level of requirement 'TEST_008' is not `none`, so mark the criterion `formalized` or `tested "<reason>"`
-/
#guard_msgs in
/-- A criterion without a mark. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .specified
  acceptance
    /-- One. -/
    criterion it_is_done

-- kukw: tests REQ_003.marked
/-- error: a tested criterion needs the reason why it is not formalized -/
#guard_msgs in
/-- A tested criterion without a reason. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .proved
  acceptance
    /-- One. -/
    criterion it_is_done tested " "

-- kukw: tests REQ_003.marked
/-- error: criterion 'it_is_done' is marked, but the formal level of requirement 'TEST_008' is `none`: remove the mark -/
#guard_msgs in
/-- A marked criterion of a requirement that is not formalized. -/
requirement TEST_008 where
  title := "x"
  formalLevel := .none
  acceptance
    /-- One. -/
    criterion it_is_done formalized

-- A rejected requirement declares none of its criteria.
run_cmd do
  if (← Lean.getEnv).contains `TEST_008.it_is_done then
    Lean.throwError "a criterion of a rejected requirement is declared"

/-- A formal level that Lean cannot reduce to one of its values. -/
public opaque unknownLevel : FormalLevel

/-- error: the formal level of requirement 'TEST_004' is not a constant: write it as `.none`, `.specified`, `.modelChecked` or `.proved` -/
#guard_msgs in
/-- Kukw shall do something at a formal level that cannot be read. -/
requirement TEST_004 where
  title := "An unknown formal level"
  formalLevel := unknownLevel

/-! ## Withdrawn requirements -/

-- kukw: tests REQ_002.replaces_declaration, REQ_002.reason_required
/-- Replaced by TEST_001. This ID was never declared, and withdrawing it uses up its number. -/
withdrawn_requirement TEST_005

-- The withdrawal records the ID and the reason.
-- kukw: tests REQ_002.reason_required
#guard TEST_005.id == `TEST_005 &&
  TEST_005.reason == "Replaced by TEST_001. This ID was never declared, and withdrawing it uses up its number."

-- The withdrawn ID is registered, and it is not a requirement.
-- kukw: tests REQ_002.replaces_declaration; checks RequirementIds.declared_or_withdrawn
run_cmd do
  let env ← Lean.getEnv
  unless (withdrawnRequirementIds env).contains `TEST_005 do
    Lean.throwError "TEST_005 is not registered as withdrawn"
  if (requirementIds env).contains `TEST_005 then
    Lean.throwError "TEST_005 is registered as a requirement"

-- kukw: tests REQ_002.never_redeclared; checks RequirementIds.never_redeclared
/-- error: requirement 'TEST_005' is withdrawn: its ID is never declared again -/
#guard_msgs in
/-- Kukw shall do something with a withdrawn ID. -/
requirement TEST_005 where
  title := "x"
  formalLevel := .none

-- kukw: tests REQ_002.never_redeclared; checks RequirementIds.valid_withdrawal
/-- error: requirement 'TEST_005' is already withdrawn -/
#guard_msgs in
/-- Withdrawn twice. -/
withdrawn_requirement TEST_005

-- kukw: tests REQ_002.never_redeclared; checks RequirementIds.declared_or_withdrawn
/-- error: requirement 'TEST_001' is declared: replace its declaration with the withdrawal -/
#guard_msgs in
/-- Withdrawn while it is still declared. -/
withdrawn_requirement TEST_001

-- kukw: tests REQ_002.reason_required
/-- error: a withdrawn requirement needs the reason in the doc comment -/
#guard_msgs in
/--   -/
withdrawn_requirement TEST_006

-- kukw: tests REQ_002.reason_required
/-- error: a withdrawn requirement needs the reason in the doc comment -/
#guard_msgs in
withdrawn_requirement TEST_006

-- kukw: tests REQ_002.declared_area; checks RequirementIds.valid_withdrawal
/-- error: requirement area 'NOPE' is not declared: declare it with `requirement_area NOPE` -/
#guard_msgs in
/-- Undeclared area. -/
withdrawn_requirement NOPE_001

-- kukw: tests REQ_002.id_form
/-- error: invalid requirement ID 'TEST_06': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Not in the form of an ID. -/
withdrawn_requirement TEST_06
