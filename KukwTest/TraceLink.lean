module

public import Veil
public import Kukw.TraceLink
public import KukwTest.Requirement
meta import Kukw.TraceLink

/-!
Tests for the `formalizes` command.
The area, the requirements and the model are fictional.
-/

open Kukw

/-- A fictional area for tests. -/
requirement_area LINK

/-- The system shall have at most one leader. -/
requirement LINK_001 where
  title := "One leader"
  formalLevel := .modelChecked

/-- The system shall elect a leader only when there is none. -/
requirement LINK_002 where
  title := "Elect only without a leader"
  formalLevel := .specified

veil module LinkTest

type node
relation leader : node → Bool

#gen_state

after_init {
  leader N := false
}

action elect (n : node) {
  require ∀ m, ¬ leader m
  leader n := true
}

-- A property and an action are linked by their names inside the model.
safety [single_leader] leader N ∧ leader M → N = M
formalizes LINK_001 with single_leader
formalizes LINK_002 with elect, single_leader
-- A requirement declared in an imported module is linked in the same way.
formalizes TEST_001 with single_leader

#gen_spec

end LinkTest

-- The links are recorded with the full names of the declarations.
run_cmd do
  let links := traceLinks (← Lean.getEnv)
  let expected : Array TraceLink := #[
    { requirementId := `LINK_001, decl := `LinkTest.single_leader },
    { requirementId := `LINK_002, decl := `LinkTest.elect },
    { requirementId := `LINK_002, decl := `LinkTest.single_leader },
    { requirementId := `TEST_001, decl := `LinkTest.single_leader }
  ]
  for link in expected do
    unless links.contains link do
      Lean.throwError m!"trace link {repr link} is not recorded"

/-- error: Unknown constant `LINK_999` -/
#guard_msgs in
formalizes LINK_999 with LinkTest.single_leader

/-- error: 'LinkTest.single_leader' is not a requirement: declare it with `requirement` -/
#guard_msgs in
formalizes LinkTest.single_leader with LinkTest.single_leader

/-- error: Unknown constant `LinkTest.no_such_property` -/
#guard_msgs in
formalizes LINK_001 with LinkTest.no_such_property

-- kukw: tests REQ_002
-- `TEST_005` is withdrawn in `KukwTest.Requirement`.
/-- error: requirement 'TEST_005' is withdrawn: a spec does not link to it -/
#guard_msgs in
formalizes TEST_005 with LinkTest.single_leader
