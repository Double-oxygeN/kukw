module

public import Kukw.Requirement
public import KukwTest.Requirement
meta import Kukw.Requirement

/-!
Tests for `Kukw.Requirement.Basic`: the requirements and withdrawals read across
modules, and the commands that check them against the modules a module imports.
The area `TEST`, its requirements and the withdrawn `TEST_005` are declared in
`KukwTest.Requirement`, which this module imports.
-/

open Kukw

-- The requirements and withdrawals of an imported module are read.
-- kukw: tests REQ_002.never_redeclared
run_cmd do
  let env ← Lean.getEnv
  unless (withdrawnIds env).contains `TEST_005 do
    Lean.throwError "the withdrawal TEST_005 of the imported module is not read"
  unless (requirementIds env).contains `TEST_001 do
    Lean.throwError "the requirement TEST_001 of the imported module is not read"

-- kukw: tests REQ_002.never_redeclared; checks RequirementIds.never_redeclared
/-- error: ID 'TEST_005' is withdrawn: no requirement is declared with it again -/
#guard_msgs in
/-- Kukw shall do something with an ID withdrawn in another module. -/
requirement TEST_005 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- An area that an imported module declares is not declared again.
-- kukw: tests REQ_004.declared_once; checks RequirementIds.area_not_redeclared, RequirementIds.areas_in_one_module
/-- error: requirement area 'TEST' is already declared -/
#guard_msgs in
/-- Declared again in another module. -/
requirement_area TEST

-- The areas of an imported module are read with their descriptions.
-- kukw: tests REQ_004.readable
run_cmd do
  let areas := declaredRequirementAreas (← Lean.getEnv)
  unless areas.any (fun area => area.name == `TEST && area.description == "A fictional area for tests.") do
    Lean.throwError m!"the area TEST of the imported module is not read: {repr areas}"

-- kukw: tests REQ_002.in_area_module; checks RequirementIds.withdrawals_in_area_module
/-- error: ID 'TEST_006' must be withdrawn in the module that declares its area 'TEST', KukwTest.Requirement -/
#guard_msgs in
/-- Withdrawn outside the module of its area. -/
withdrawn_id TEST_006

-- The form of requirement IDs, read by the `kukw` command as well as by the commands.
#guard (AreaPrefix.read? "CORE").isSome && (AreaPrefix.read? "A2").isSome && (AreaPrefix.read? "Core").isNone && (AreaPrefix.read? "").isNone

-- The terms of an imported module are read, with the terms that they refer to.
-- kukw: tests REQ_007.readable
run_cmd do
  let terms := (glossaryTerms (← Lean.getEnv)).filter (·.name.toString.startsWith "test_")
  unless terms.map (fun t => (t.name, t.definition.terms)) == #[(`test_flag, []), (`test_set, [`test_flag])] do
    Lean.throwError m!"the terms of the imported module are not read: {repr terms}"
