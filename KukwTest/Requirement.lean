module

public import Kukw.Requirement
meta import Kukw.Requirement

/-!
Tests for the `requirement_area`, `requirement` and `withdrawn_id` commands.
The area and the requirements are fictional.
-/

open Kukw

/-- A fictional area for tests. -/
requirement_area TEST

/-- Kukw shall do something
that takes two lines to state. -/
-- kukw: tests REQ_003.accepts_requirement, REQ_003.accepts_criterion, REQ_003.declared_as, REQ_006.accepts_level, REQ_005.accepts_pattern
requirement TEST_001 where
  title := "An example"
  acceptance
    /-- Something is done. -/
    criterion it_is_done proved
      shall "do something"
    /-- Nothing else is done,
    on two lines. -/
    criterion nothing_else tested
      where "a feature is included" while "a state holds"
      if "something unwanted happens"
      shall "do nothing else"

/-- Kukw shall do something without formalizing it. -/
-- kukw: tests REQ_003.accepts_criterion, REQ_006.accepts_level, REQ_005.accepts_pattern
requirement TEST_007 where
  title := "A requirement that is not formalized"
  acceptance
    /-- When something happens, it is done. -/
    criterion it_is_done untested
      when "something happens"
      shall "do it"
    /-- Das System tut etwas. -/
    criterion in_german modelChecked
      while "ein Zustand gilt"
      shall "etwas tun"
    /-- A criterion may be named after a field that a requirement no longer has. -/
    criterion formalLevel tested
      shall "do it"

/-- Kukw shall do something else. -/
requirement TEST_1000 where
  title := "A requirement with a four-digit number"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- The fields are filled in from the declaration.
-- kukw: tests REQ_003.accepts_requirement
#guard TEST_001.id == `TEST_001
#guard TEST_001.statement == "Kukw shall do something\nthat takes two lines to state."
#guard TEST_001.title == "An example"
#guard TEST_1000.acceptance == [TEST_1000.holds]

-- Each criterion is declared as `<ID>.<name>`, with its statement, its pattern and
-- its level, and the requirement lists its criteria in order.
-- kukw: tests REQ_003.accepts_criterion, REQ_003.declared_as, REQ_006.accepts_level, REQ_005.accepts_pattern
#guard TEST_001.it_is_done ==
  ({ requirementId := `TEST_001, name := `it_is_done, statement := "Something is done.",
     pattern := { response := "do something" }, level := .proved } : Criterion)
-- kukw: tests REQ_003.accepts_criterion, REQ_006.accepts_level
#guard TEST_001.nothing_else.statement == "Nothing else is done,\non two lines." &&
  TEST_001.nothing_else.level == .tested
-- The slots of a pattern are recorded apart, each as written after its keyword.
-- kukw: tests REQ_005.accepts_pattern, REQ_005.readable
#guard TEST_001.nothing_else.pattern ==
  { feature := some "a feature is included", state := some "a state holds",
    trigger := some (.unwanted "something unwanted happens"), response := "do nothing else" }
-- kukw: tests REQ_005.accepts_pattern, REQ_005.readable
#guard TEST_007.it_is_done.pattern == { trigger := some (.event "something happens"), response := "do it" }
-- The slots may be in any language, and a pattern is required whatever the level.
-- kukw: tests REQ_005.accepts_pattern
#guard TEST_007.in_german.pattern == { state := some "ein Zustand gilt", response := "etwas tun" }
-- Every level is accepted.
-- kukw: tests REQ_006.accepts_level
#guard TEST_007.it_is_done.level == .untested && TEST_007.in_german.level == .modelChecked &&
  TEST_007.formalLevel.level == .tested
-- A criterion may be named `formalLevel`, which is not a field of a requirement.
-- kukw: tests REQ_003.accepts_criterion
#guard TEST_007.formalLevel.name == `formalLevel
-- kukw: tests REQ_003.declared_as
#guard TEST_001.acceptance == [TEST_001.it_is_done, TEST_001.nothing_else]
#guard TEST_001.it_is_done.fullName == `TEST_001.it_is_done

-- The criteria are recorded, with their patterns, so that the `kukw` command can read them.
-- kukw: tests REQ_003.readable, REQ_005.readable
run_cmd do
  let recorded := (criteria (← Lean.getEnv)).filter (·.requirementId == `TEST_001)
  unless recorded == #[TEST_001.it_is_done, TEST_001.nothing_else] do
    Lean.throwError m!"the criteria of TEST_001 are not recorded: {repr recorded}"

-- The level of each criterion is recorded beside its name, so that the `kukw` command can read it.
-- kukw: tests REQ_006.readable
run_cmd do
  let recorded := ((criteria (← Lean.getEnv)).filter (·.requirementId == `TEST_007)).map fun c => (c.name, c.level)
  unless recorded == #[(`it_is_done, .untested), (`in_german, .modelChecked), (`formalLevel, .tested)] do
    Lean.throwError m!"the levels of the criteria of TEST_007 are not recorded: {repr recorded}"

-- The area is declared with its description.
-- kukw: tests REQ_004.accepts_area
#guard RequirementArea.TEST.name == `TEST
-- kukw: tests REQ_004.accepts_area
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
-- kukw: tests REQ_004.accepts_prefix; checks RequirementIdText.isAreaPrefix_of_form
#guard (AreaPrefix.read? "CORE").isSome && (AreaPrefix.read? "A2").isSome && (AreaPrefix.read? "Z").isSome && (AreaPrefix.read? "A0Z9").isSome
-- kukw: tests REQ_004.rejects_other_prefix; checks RequirementIdText.form_of_isAreaPrefix
#guard (AreaPrefix.read? "").isNone && (AreaPrefix.read? "Core").isNone && (AreaPrefix.read? "2CORE").isNone &&
  (AreaPrefix.read? "CO_RE").isNone && (AreaPrefix.read? "CO-RE").isNone && (AreaPrefix.read? "ÄB").isNone && (AreaPrefix.read? "AÄ").isNone

-- ID parsing: an ID of the form is read as its area and its number.
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.readId_idText
#guard splitRequirementId? "CORE_001" == some ({ text := "CORE" }, "001")
-- kukw: tests REQ_004.accepts_id; checks RequirementIdText.readId_idText
#guard splitRequirementId? "A2_1234" == some ({ text := "A2" }, "1234")
-- Another text is not an ID.
-- kukw: tests REQ_004.rejects_other_id; checks RequirementIdText.idText_readId
#guard splitRequirementId? "CORE_01" == none && splitRequirementId? "CORE_000" == none &&
  splitRequirementId? "Core_001" == none && splitRequirementId? "CORE_00a" == none &&
  splitRequirementId? "CORE_X_001" == none && splitRequirementId? "_001" == none &&
  splitRequirementId? "2CORE_001" == none && splitRequirementId? "CORE001" == none
-- A number has one text: padding to more than three digits is not an ID.
-- kukw: tests REQ_004.rejects_other_id; checks RequirementIdText.readId_eq
#guard splitRequirementId? "CORE_0001" == none && splitRequirementId? "CORE_01000" == none

-- kukw: tests REQ_004.declared_once; checks RequirementIds.area_not_redeclared, RequirementIds.areas_in_one_module
/-- error: requirement area 'TEST' is already declared -/
#guard_msgs in
/-- Declared twice. -/
requirement_area TEST

-- kukw: tests REQ_004.rejects_other_prefix, REQ_004.form_message
/-- error: invalid area prefix 'Test': use an upper-case letter from A to Z followed by such letters and digits 0 to 9, such as CORE -/
#guard_msgs in
/-- Not upper case. -/
requirement_area Test

-- kukw: tests REQ_004.rejects_other_prefix, REQ_004.form_message
/-- error: invalid area prefix 'Foo.TEST': use an upper-case letter from A to Z followed by such letters and digits 0 to 9, such as CORE -/
#guard_msgs in
/-- Not atomic. -/
requirement_area Foo.TEST

-- kukw: tests REQ_004.no_description
/-- error: a requirement area needs its description in the doc comment -/
#guard_msgs in
requirement_area NODOC

-- kukw: tests REQ_004.no_description
/-- error: a requirement area needs its description in the doc comment -/
#guard_msgs in
/--   -/
requirement_area EMPTY

-- A rejected area is not declared.
-- kukw: tests REQ_004.no_description, REQ_004.rejects_other_prefix
run_cmd do
  let areas := requirementAreas (← Lean.getEnv)
  for area in [`NODOC, `EMPTY, `Test, `Foo.TEST] do
    if areas.contains area then
      Lean.throwError m!"the rejected area {area} is declared"

-- kukw: tests REQ_004.rejects_other_id, REQ_004.form_message
/-- error: invalid requirement ID 'TEST_01': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Too few digits. -/
requirement TEST_01 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_004.rejects_other_id, REQ_004.form_message
/-- error: invalid requirement ID 'TEST_0002': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Padded to more than three digits. -/
requirement TEST_0002 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_003.rejects_other_requirement
/-- error: a requirement needs its statement in the doc comment -/
#guard_msgs in
/--   -/
requirement TEST_002 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_003.rejects_other_requirement
/-- error: a requirement needs its statement in the doc comment -/
#guard_msgs in
requirement TEST_002 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_004.rejects_other_id, REQ_004.form_message
/-- error: invalid requirement ID 'Foo.TEST_002': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Not atomic. -/
requirement Foo.TEST_002 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_004.declared_area; checks RequirementIds.requirements_see_area
/-- error: requirement area 'NOPE' is not declared: declare it with `requirement_area NOPE` -/
#guard_msgs in
/-- Undeclared area. -/
requirement NOPE_001 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_002.never_redeclared
/-- error: requirement 'TEST_001' is already declared -/
#guard_msgs in
/-- Declared twice. -/
requirement TEST_001 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

/-! ## Acceptance criteria -/

-- kukw: tests REQ_003.unique_name
/-- error: criterion 'it_is_done' is already declared in requirement 'TEST_008' -/
#guard_msgs in
/-- Two criteria with one name. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "do one thing"
    /-- Two. -/
    criterion it_is_done untested
      shall "do another thing"

-- A criterion is not named after a field of a requirement, whose projection
-- would hide it.
-- kukw: tests REQ_003.rejects_other_criterion
/-- error: invalid criterion name 'title': it is the name of a field of a requirement -/
#guard_msgs in
/-- A criterion named after a field. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion title untested
      shall "do one thing"

-- A `kukw:` comment cannot name a criterion whose name needs `«»`. As for a term,
-- `«»` is an error also where the name does not need it.
-- kukw: tests REQ_003.rejects_other_criterion
/-- error: invalid criterion name '«表示する»': use one identifier, without `«»`, such as `prints_version` -/
#guard_msgs in
/-- A criterion with a name in characters that Lean does not take in an identifier. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion «表示する» untested
      shall "do one thing"

-- kukw: tests REQ_003.rejects_other_criterion
/-- error: invalid criterion name '«it_is_done»': use one identifier, without `«»`, such as `prints_version` -/
#guard_msgs in
/-- A criterion with a name in `«»`. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion «it_is_done» untested
      shall "do one thing"

-- kukw: tests REQ_003.rejects_other_criterion
/-- error: invalid criterion name 'a.b': use one identifier, without `«»`, such as `prints_version` -/
#guard_msgs in
/-- A criterion with a dotted name. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion a.b untested
      shall "do one thing"

-- kukw: tests REQ_003.rejects_other_criterion
/-- error: a criterion needs its statement in the doc comment -/
#guard_msgs in
/-- A criterion without a statement. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /--  -/
    criterion it_is_done untested
      shall "do one thing"

-- kukw: tests REQ_003.rejects_other_criterion
/-- error: a criterion needs its statement in the doc comment -/
#guard_msgs in
/-- A criterion without a doc comment. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "do one thing"
    criterion nothing_else untested
      shall "do nothing else"

-- kukw: tests REQ_005.rejects_other_pattern
/-- error: the slot after `when` of criterion 'it_is_done' is empty: write its text -/
#guard_msgs in
/-- A criterion with a blank slot. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      when "  "
      shall "do one thing"

-- kukw: tests REQ_005.rejects_other_pattern
/-- error: the slot after `shall` of criterion 'it_is_done' is empty: write its text -/
#guard_msgs in
/-- A criterion with an empty response. -/
requirement TEST_008 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall ""

-- kukw: end
/-- Whether the parser accepts `src` as a whole command. -/
meta def parsesCommand (src : String) : Lean.CoreM Bool := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `command src with
  | .ok stx => return stx.getPos?.isSome && (stx.getTailPos?.map (·.byteIdx)) == some src.trimAsciiEnd.toString.utf8ByteSize
  | .error _ => return false

/-- Whether the parser accepts a requirement with the lines `parts` after `where`. -/
meta def parsesRequirement (parts : List String) : Lean.CoreM Bool :=
  parsesCommand ("/-- A requirement. -/\nrequirement TEST_008 where\n" ++ "\n".intercalate parts ++ "\n")

/-- The line of a requirement that gives its title. -/
meta def titleLine : String := "  title := \"x\""

/-- The lines of a criterion named `name`. -/
meta def criterionLines (name : String) : String :=
  "    /-- One. -/\n    criterion " ++ name ++ " untested\n      shall \"x\""

-- A requirement has a title and `acceptance` with one or more criteria, in this order.
-- kukw: tests REQ_003.accepts_requirement
run_cmd Lean.Elab.Command.liftCoreM do
  for criteria in [[criterionLines "a"], [criterionLines "a", criterionLines "b"]] do
    unless ← parsesRequirement ([titleLine, "  acceptance"] ++ criteria) do
      throwError m!"the requirement is not accepted with the criteria: {criteria}"

-- A requirement without a title, without `acceptance` or without a criterion in it,
-- or with a part twice, in another order, or that it does not know, is not accepted.
-- kukw: tests REQ_003.rejects_other_requirement
run_cmd Lean.Elab.Command.liftCoreM do
  let acceptance := ["  acceptance", criterionLines "a"]
  for parts in [[], acceptance, [titleLine], [titleLine, "  acceptance"], [titleLine, criterionLines "a"],
      [titleLine, titleLine] ++ acceptance, [titleLine] ++ acceptance ++ ["  acceptance", criterionLines "b"],
      acceptance ++ [titleLine], [titleLine, "  version := \"1\""] ++ acceptance,
      [titleLine] ++ acceptance ++ ["  version := \"1\""]] do
    if ← parsesRequirement parts then
      throwError m!"the requirement is accepted: {parts}"

-- kukw: end
/-- A requirement with one criterion, `criterion it_is_done` followed by `rest`, as a command for the parser. -/
meta def withCriterion (rest : String) : String :=
  "/-- A criterion. -/\nrequirement TEST_008 where\n  title := \"x\"\n" ++
    "  acceptance\n    /-- One. -/\n    criterion it_is_done " ++ rest ++ "\n"

/-- Whether the parser accepts the requirement of `withCriterion rest` as a whole command. -/
meta def parsesCriterion (rest : String) : Lean.CoreM Bool :=
  parsesCommand (withCriterion rest)

/-- Whether the parser accepts the criterion `pattern`, at the level `untested`, as a whole command. -/
meta def parsesPattern (pattern : String) : Lean.CoreM Bool :=
  parsesCriterion ("untested\n      " ++ pattern)

-- Each level is accepted right after the name of a criterion.
-- kukw: tests REQ_006.accepts_level
run_cmd Lean.Elab.Command.liftCoreM do
  for level in ["untested", "tested", "modelChecked", "proved"] do
    unless ← parsesCriterion (level ++ " shall \"x\"") do
      throwError m!"the level is not accepted: {level}"

-- A criterion without a level, with another word in its place, such as
-- `formalized`, or with a string after its level, is not accepted.
-- kukw: tests REQ_006.rejects_other_level
run_cmd Lean.Elab.Command.liftCoreM do
  for rest in ["shall \"x\"", "formalized shall \"x\"", "tested \"a reason\" shall \"x\"",
      "Proved shall \"x\"", "specified shall \"x\"", "proved tested shall \"x\""] do
    if ← parsesCriterion rest then
      throwError m!"the criterion is accepted: {rest}"

-- Each pattern of EARS, and their combinations in the order of EARS, are accepted.
-- kukw: tests REQ_005.accepts_pattern
run_cmd Lean.Elab.Command.liftCoreM do
  for pattern in ["shall \"x\"", "where \"f\" shall \"x\"", "while \"s\" shall \"x\"",
      "when \"e\" shall \"x\"", "if \"u\" shall \"x\"", "where \"f\" while \"s\" when \"e\" shall \"x\"",
      "where \"f\" while \"s\" if \"u\" shall \"x\""] do
    unless ← parsesPattern pattern do
      throwError m!"the pattern is not accepted: {pattern}"

-- A pattern without `shall`, with both `when` and `if`, with a keyword twice or in
-- another order, or with `then`, is not accepted.
-- kukw: tests REQ_005.rejects_other_pattern
run_cmd Lean.Elab.Command.liftCoreM do
  for pattern in ["", "when \"e\"", "when \"e\" if \"u\" shall \"x\"", "if \"u\" when \"e\" shall \"x\"",
      "while \"s\" where \"f\" shall \"x\"", "when \"e\" while \"s\" shall \"x\"",
      "while \"s\" while \"t\" shall \"x\"", "shall \"x\" shall \"y\"", "if \"u\" then shall \"x\"",
      "shall \"x\" when \"e\""] do
    if ← parsesPattern pattern then
      throwError m!"the pattern is accepted: {pattern}"

-- A rejected requirement declares none of its criteria.
run_cmd do
  if (← Lean.getEnv).contains `TEST_008.it_is_done then
    Lean.throwError "a criterion of a rejected requirement is declared"

/-! ## Withdrawn IDs -/

-- kukw: tests REQ_002.accepts_withdrawal
/-- Replaced by TEST_001. -/
withdrawn_id TEST_005

-- The withdrawal records the ID and the reason.
-- kukw: tests REQ_002.accepts_withdrawal
#guard TEST_005.id == `TEST_005 &&
  TEST_005.reason == "Replaced by TEST_001."

-- The withdrawn ID is registered, and it is not a requirement.
-- kukw: tests REQ_002.accepts_withdrawal, REQ_002.not_declared; checks RequirementIds.never_declared_and_withdrawn
run_cmd do
  let env ← Lean.getEnv
  unless (withdrawnIds env).contains `TEST_005 do
    Lean.throwError "TEST_005 is not registered as withdrawn"
  if (requirementIds env).contains `TEST_005 then
    Lean.throwError "TEST_005 is registered as a requirement"

-- kukw: tests REQ_002.never_redeclared; checks RequirementIds.never_redeclared
/-- error: ID 'TEST_005' is withdrawn: no requirement is declared with it again -/
#guard_msgs in
/-- Kukw shall do something with a withdrawn ID. -/
requirement TEST_005 where
  title := "x"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

-- kukw: tests REQ_002.withdrawn_once; checks RequirementIds.withdrawn_once
/-- error: ID 'TEST_005' is already withdrawn -/
#guard_msgs in
/-- Withdrawn twice. -/
withdrawn_id TEST_005

-- kukw: tests REQ_002.not_declared; checks RequirementIds.never_declared_and_withdrawn
/-- error: requirement 'TEST_001' is declared: replace its declaration with the withdrawal -/
#guard_msgs in
/-- Withdrawn while it is still declared. -/
withdrawn_id TEST_001

-- kukw: tests REQ_002.reason_required
/-- error: a withdrawn ID needs the reason in the doc comment -/
#guard_msgs in
/--   -/
withdrawn_id TEST_006

-- kukw: tests REQ_002.reason_required
/-- error: a withdrawn ID needs the reason in the doc comment -/
#guard_msgs in
withdrawn_id TEST_006

-- kukw: tests REQ_002.declared_area; checks RequirementIds.withdrawal_area_declared
/-- error: requirement area 'NOPE' is not declared: declare it with `requirement_area NOPE` -/
#guard_msgs in
/-- Undeclared area. -/
withdrawn_id NOPE_001

-- kukw: tests REQ_004.rejects_other_id, REQ_004.form_message
/-- error: invalid requirement ID 'TEST_06': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000 -/
#guard_msgs in
/-- Not in the form of an ID. -/
withdrawn_id TEST_06

/-! ## The glossary -/

-- Terms are declared only in the module `Requirements.Glossary`, not here.
-- kukw: tests REQ_007.in_glossary; checks Glossary.declare_of_other_module
/-- error: term 'test_flag' must be declared in the module Requirements.Glossary: the glossary is kept in one module -/
#guard_msgs in
glossary_term test_flag where
  definition := "a value that is on or off"

/-- Elaborates `cmd` as if it stood in the module `Requirements.Glossary`, so that the declaration of terms is tested here. -/
elab "in_glossary_module " cmd:command : command => do
  let main := (← Lean.getEnv).mainModule
  Lean.modifyEnv (·.setMainModule glossaryModule)
  try Lean.Elab.Command.elabCommand cmd finally Lean.modifyEnv (·.setMainModule main)

-- kukw: tests REQ_007.accepts_term
in_glossary_module glossary_term test_flag where
  definition := " a value that is on or off "

-- kukw: tests REQ_007.accepts_term, REQ_007.accepts_reference
in_glossary_module glossary_term test_set where
  display := "set flag"
  definition := "a {test_flag} that is on, written `\{on}`"

-- A term is recorded with its display name, its definition and the terms that
-- the definition refers to, without the whitespace around the definition.
-- kukw: tests REQ_007.accepts_term, REQ_007.accepts_reference
#guard Glossary.test_flag == { name := `test_flag, definition := "a value that is on or off" }
-- kukw: tests REQ_007.accepts_term, REQ_007.accepts_reference
#guard Glossary.test_set == ({
  name := `test_set, display := some "set flag",
  definition := { parts := [.text "a ", .term `test_flag, .text " that is on, written `{on}`"] } } : GlossaryTerm)
#guard Glossary.test_flag.shownName == "test_flag" && Glossary.test_set.shownName == "set flag"

-- kukw: tests REQ_007.accepts_term, REQ_007.rejects_other_term
run_cmd Lean.Elab.Command.liftCoreM do
  unless ← parsesCommand "glossary_term a where\n  display := \"b\"\n  definition := \"c\"" do
    throwError "the declaration of a term is not accepted"
  for src in ["glossary_term a", "glossary_term a where", "glossary_term a where\n  display := \"b\"",
      "glossary_term a where\n  definition := \"c\"\n  display := \"b\""] do
    if ← parsesCommand src then
      throwError m!"the declaration of a term is accepted: {src}"

-- kukw: tests REQ_007.rejects_other_term
/-- error: the definition of term 'test_other' is empty: write what the term means -/
#guard_msgs in
in_glossary_module glossary_term test_other where
  definition := "  "

-- kukw: tests REQ_007.rejects_other_term
/-- error: the display name of term 'test_other' is empty: write it, or leave out `display` -/
#guard_msgs in
in_glossary_module glossary_term test_other where
  display := " "
  definition := "something else"

-- kukw: tests REQ_007.accepts_name; checks Glossary.isTermName_of_form
#guard isValidTermName "veil_property" && isValidTermName "x" && isValidTermName "α₁" &&
  isValidTermName "REQ" && isValidTermName "req_001" && isValidTermName "REQ_01"
-- kukw: tests REQ_007.rejects_other_name; checks Glossary.form_of_isTermName, Glossary.no_dot_of_isTermName, Glossary.no_quote_of_isTermName
#guard !isValidTermName "" && !isValidTermName "a.b" && !isValidTermName "REQ_001" && !isValidTermName "a b" &&
  !isValidTermName "1a" && !isValidTermName "«a»" && !isValidTermName "a-b" && !isValidTermName "用語"

-- kukw: tests REQ_007.rejects_other_name; checks Glossary.declare_of_not_isTermName
/-- error: invalid reference name 'TEST_001': use one identifier, without `«»`, that is not the ID of a requirement, such as `veil_property` -/
#guard_msgs in
in_glossary_module glossary_term TEST_001 where
  definition := "named like a requirement"

-- kukw: tests REQ_007.rejects_other_name; checks Glossary.declare_of_not_isTermName
/-- error: invalid reference name 'test.other': use one identifier, without `«»`, that is not the ID of a requirement, such as `veil_property` -/
#guard_msgs in
in_glossary_module glossary_term test.other where
  definition := "a name of two components"

-- kukw: tests REQ_007.rejects_other_name; checks Glossary.declare_of_not_isTermName
/-- error: invalid reference name '«test_other»': use one identifier, without `«»`, that is not the ID of a requirement, such as `veil_property` -/
#guard_msgs in
in_glossary_module glossary_term «test_other» where
  definition := "a name written with quotes"

-- kukw: tests REQ_007.declared_once; checks Glossary.declare_of_declared, Glossary.nodup_names
/-- error: term 'test_flag' is already declared -/
#guard_msgs in
in_glossary_module glossary_term test_flag where
  definition := "declared twice"

-- A definition does not refer to a term that is not declared, or to its own term.
-- kukw: tests REQ_007.unresolved; checks Glossary.declare_of_unresolved
/-- error: 'test_other' is not a term of the glossary that is declared before it: declare it with `glossary_term test_other` in the module Requirements.Glossary -/
#guard_msgs in
in_glossary_module glossary_term test_other where
  definition := "not {test_other}"

-- A rejected term is not declared.
-- kukw: tests REQ_007.rejects_other_term, REQ_007.unresolved
run_cmd do
  let env ← Lean.getEnv
  if (glossaryTerms env).any (·.name == `test_other) || env.contains `Kukw.Glossary.test_other then
    Lean.throwError "a rejected term is declared"

-- kukw: tests REQ_005.accepts_pattern, REQ_007.accepts_reference
/-- Kukw shall refer to terms. -/
requirement TEST_009 where
  title := "References to terms"
  acceptance
    /-- A set flag is shown. -/
    criterion shown untested
      where "{test_flag}" while "フラグが{test_set}である" when "`\{x}` is } written"
      shall "show the {test_set} and the {test_flag}"

-- Each slot is recorded with the terms that it refers to.
-- kukw: tests REQ_007.accepts_reference, REQ_007.readable; checks Glossary.resolves_iff
#guard TEST_009.shown.pattern.slots.map (·.terms) == [[`test_flag], [`test_set], [], [`test_set, `test_flag]]
-- kukw: tests REQ_007.accepts_reference
#guard TEST_009.shown.pattern.slots.map (·.render (s!"<{·}>")) ==
  ["<test_flag>", "フラグが<test_set>である", "`{x}` is } written", "show the <test_set> and the <test_flag>"]

-- kukw: tests REQ_007.unresolved; checks Glossary.resolves_iff
/-- error: 'test_flg' is not a term of the glossary that is declared before it: this module does not import Requirements.Glossary, which declares the terms -/
#guard_msgs in
/-- A misspelled reference. -/
requirement TEST_010 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "show the {test_flg}"

-- Another declaration of the name does not hide a term, and is not taken for one.
namespace Other
def test_flag := 0
def test_flg := 0

-- kukw: tests REQ_007.accepts_reference
/-- A reference where another declaration has the name of the term. -/
requirement TEST_011 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "show the {test_flag}"

-- kukw: tests REQ_007.unresolved; checks Glossary.resolves_iff
/-- error: 'test_flg' is not a term of the glossary that is declared before it: this module does not import Requirements.Glossary, which declares the terms -/
#guard_msgs in
/-- A declaration that is not a term. -/
requirement TEST_010 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "show the {test_flg}"
end Other

-- A `{` that starts no reference is an error, and `}` alone is not.
-- kukw: tests REQ_007.rejects_other_reference
run_cmd Lean.Elab.Command.liftCoreM do
  for pattern in ["shall \"a \\{ b\"", "shall \"a } b\"", "shall \"{a}\""] do
    unless ← parsesPattern pattern do
      throwError m!"the slot is not accepted: {pattern}"
  for pattern in ["shall \"a { b\"", "shall \"a {b\"", "shall \"{}\"", "shall \"{...}\"", "shall \"{a b}\""] do
    if ← parsesPattern pattern then
      throwError m!"the slot is accepted: {pattern}"

-- A reference to a name that no term can have says how references are written.
-- kukw: tests REQ_007.rejects_other_reference
/-- error: 'a.b' is not the reference name of a term: a reference is written `{name}`, with one identifier, without `«»`, that is not the ID of a requirement; write `\{` for the character `{` -/
#guard_msgs in
/-- A reference with a dot. -/
requirement TEST_010 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "show {a.b}"

-- kukw: tests REQ_007.rejects_other_reference
/-- error: '«test_flag»' is not the reference name of a term: a reference is written `{name}`, with one identifier, without `«»`, that is not the ID of a requirement; write `\{` for the character `{` -/
#guard_msgs in
/-- A reference written with quotes. -/
requirement TEST_010 where
  title := "x"
  acceptance
    /-- One. -/
    criterion it_is_done untested
      shall "show {«test_flag»}"

-- Whitespace, a line break or a comment inside the braces is an error.
-- kukw: tests REQ_007.rejects_other_reference
/-- error: the reference to 'test_flag' has whitespace or a comment inside its braces: write `{test_flag}` -/
#guard_msgs in
in_glossary_module glossary_term test_other where
  definition := "a { test_flag}"

-- kukw: tests REQ_007.rejects_other_reference
/-- error: the reference to 'test_flag' has whitespace or a comment inside its braces: write `{test_flag}` -/
#guard_msgs in
in_glossary_module glossary_term test_other where
  definition := "a {test_flag
    }"

-- kukw: tests REQ_007.rejects_other_reference
/-- error: the reference to 'test_flag' has whitespace or a comment inside its braces: write `{test_flag}` -/
#guard_msgs in
in_glossary_module glossary_term test_other where
  definition := "a {/- c -/test_flag}"

-- The terms are recorded in the order they are declared, so that the `kukw`
-- command can read them, and are public, with their values exposed and their
-- definitions as doc comments.
-- kukw: tests REQ_007.readable
run_cmd do
  let env ← Lean.getEnv
  let recorded := (glossaryTerms env).filter (·.name.toString.startsWith "test_")
  unless recorded == #[Glossary.test_flag, Glossary.test_set] do
    Lean.throwError m!"the terms are not recorded: {repr recorded}"
  unless ((env.setExporting true).find? `Kukw.Glossary.test_set).any (·.hasValue) do
    Lean.throwError "the value of the term is not exposed"
  unless (← Lean.findDocString? env `Kukw.Glossary.test_set) == some "a test_flag that is on, written `{on}`" do
    Lean.throwError "the definition is not the doc comment of the term"
