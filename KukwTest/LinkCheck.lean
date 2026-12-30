module

public import Veil
public import Kukw.TraceLink
public import Kukw.LinkCheck
meta import Kukw.LinkCheck

/-!
Tests for `Kukw.LinkCheck`.
The area and the requirements are fictional.
-/

open Kukw Kukw.LinkCheck

/-- A fictional area for tests. -/
requirement_area COVER

/-- The system shall do things at several levels. -/
requirement COVER_001 where
  title := "Several things"
  acceptance
    /-- The first thing holds. -/
    criterion first proved
      shall "do what it states"
    /-- The second thing is done. -/
    criterion second tested
      shall "do what it states"
    /-- The third thing holds. -/
    criterion third proved
      shall "do what it states"
    /-- The fourth thing holds. -/
    criterion fourth proved
      shall "do what it states"

/-- The system shall do something that is not tested. -/
requirement COVER_002 where
  title := "Not tested"
  acceptance
    /-- Something is done. -/
    criterion it_is_done untested
      shall "do what it states"

/-- The system shall do things that a model checks. -/
requirement COVER_003 where
  title := "Model checked"
  acceptance
    /-- A property and an action of the model are linked. -/
    criterion checked modelChecked
      shall "do what it states"
    /-- Only an action of the model is linked. -/
    criterion only_action modelChecked
      shall "do what it states"
    /-- A property and a theorem are linked. -/
    criterion with_theorem modelChecked
      shall "do what it states"
    /-- Nothing is linked. -/
    criterion nothing_linked modelChecked
      shall "do what it states"

/-- A theorem proved by hand. -/
public theorem cover_first : True := trivial
formalizes COVER_001.first as True with cover_first

veil module CoverTest

type node
relation on : node → Bool

#gen_state

after_init {
  on N := false
}

action turn_on (n : node) {
  on n := true
}

safety [stays] on N → on N

#gen_spec

formalizes COVER_003.checked with stays, turn_on
formalizes COVER_003.only_action with turn_on
formalizes COVER_003.with_theorem with stays
formalizes COVER_003.with_theorem as True with cover_first
-- An action is not a proof, but may be linked to a criterion below `proved`.
formalizes COVER_001.fourth with turn_on
formalizes COVER_002.it_is_done with turn_on

end CoverTest

/-! ## Theorems about a Veil model -/

-- The names of what Veil assembles for a model are Veil's.
#guard #[Veil.assembledInvariantsName, Veil.assembledSafetiesName, Veil.assembledInitName, Veil.assembledNextActName,
    Veil.assembledNextName, Veil.assembledNextTrName, Veil.assembledNextStepName, Veil.assembledRTSName] ==
  #[`Invariants, `Safeties, `Init, `NextAct, `Next, `NextTr, `NextStep, `relationalTransitionSystem]

-- In this model, the property `wrong` does not hold: `#gen_theorems` is not run,
-- and a theorem about the runs of the model can rest on it.
veil module WrongTest

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true
}

safety [wrong] flag = false
invariant [boolean] flag = true ∨ flag = false

#gen_spec

temporal (only := verify) [never_set] □ ⌜ flag = false ⌝
prove_temporal_by [never_set]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

/-- The statement of the theorem, hidden in a definition. -/
def Hidden : Prop := temporal_theorem_body_of% never_set
/-- The statement of the theorem, hidden in the constructor of an inductive type. -/
inductive Wrapped : Prop
  | intro : Hidden → Wrapped

theorem hidden : Hidden := never_set._proof
theorem wrapped : Wrapped := .intro hidden
/-- A statement that uses only the `safety` properties of the model, as Veil assembles them. -/
def HiddenSafeties : Prop := ∀ x, x = @Safeties → True
theorem safeties : HiddenSafeties := fun _ _ => trivial
/-- A theorem in the namespace of the model that is not about its runs. -/
theorem plain (b : Bool) : b = true ∨ b = false := by cases b <;> simp

end WrongTest

-- A theorem about the runs of a model is found, also when its statement is behind
-- definitions, and is not allowed at `proved`. Another theorem is not found.
-- kukw: tests TRACE_003.about_model, TRACE_003.model_theorem, TRACE_003.report; checks CriterionLinks.mem_disallowed, CriterionLinks.not_allows_proved_modelTheorem
run_cmd do
  let env ← Lean.getEnv
  let link (decl : Lean.Name) : TraceLink :=
    { requirementId := `COVER_001, criterion := `COVER_001.first, decl, linked := .theorem }
  let about := #[`WrongTest.never_set._proof, `WrongTest.hidden, `WrongTest.wrapped, `WrongTest.safeties]
  let links := (#[`WrongTest.plain, `cover_first] ++ about ++ #[`WrongTest.plain]).map link
  let found := modelTheorems env links
  unless about.all found.contains && !found.contains `WrongTest.plain && !found.contains `cover_first do
    Lean.throwError m!"unexpected theorems about a model: {found.toList}"
  let disallowed := disallowedLinks ((Kukw.criteria env).filter (·.requirementId == `COVER_001)) links found
  unless disallowed.map (·.2.decl) == about do
    Lean.throwError m!"unexpected links: {disallowed.map (·.2.decl)}"
  unless disallowedMessage COVER_001.first (link `WrongTest.hidden) ==
      "error: COVER_001.first is at proved, but it links WrongTest.hidden, a theorem about a Veil model, whose proof may rest on invariants that nothing proves: link a temporal property of the model with its formula, inside the model" do
    Lean.throwError "unexpected message"

/-- A file of the tests that links to the criterion at `tested`. -/
meta def testFile : TraceCommentCheck.CodeFile :=
  { path := "Test.lean", lineComment := "--", text := "-- kukw: tests COVER_001.second\n" }

/-- The criteria and the links of this module, of the requirements `COVER_…`. -/
meta def coverCriteria (env : Lean.Environment) : Array Criterion :=
  (Kukw.criteria env).filter (·.requirementId.toString.startsWith "COVER_")

/-- The links of this module to the requirements `COVER_…`. -/
meta def coverLinks (env : Lean.Environment) : Array TraceLink :=
  (traceLinks env).filter (·.requirementId.toString.startsWith "COVER_")

-- The criterion at `proved` that no spec links to is reported; the criteria at
-- another level are not, as linked by no spec.
-- kukw: tests TRACE_003.reported; checks CriterionLinks.mem_unlinked, CriterionLinks.not_mem_unlinked_of_ne_proved
run_cmd do
  let env ← Lean.getEnv
  let unlinked := unlinkedCriteria (coverCriteria env) (coverLinks env)
  unless unlinked.map (·.fullName) == #[`COVER_001.third] do
    Lean.throwError m!"unexpected criteria linked by no spec: {unlinked.map (·.fullName)}"

-- The criteria at `modelChecked` to which no property of a Veil model is linked
-- inside its model are reported, also one with no link at all; the criteria at
-- another level are not.
-- kukw: tests TRACE_003.no_property; checks CriterionLinks.mem_withoutProperty, CriterionLinks.not_mem_withoutProperty_of_ne
run_cmd do
  let env ← Lean.getEnv
  let found := criteriaWithoutProperty (coverCriteria env) (coverLinks env)
  unless found.map (·.fullName) == #[`COVER_003.only_action, `COVER_003.nothing_linked] do
    Lean.throwError m!"unexpected criteria model checked by no property: {found.map (·.fullName)}"

-- The links that the level of their criterion does not allow are reported with
-- their criteria: to a criterion at `proved`, a declaration that is neither a
-- theorem nor a property linked inside its model; to a criterion at
-- `modelChecked`, a declaration that is not a declaration of a Veil model linked
-- inside that model. Any link to a criterion at `tested` or `untested` is allowed.
-- kukw: tests TRACE_003.outside_model, TRACE_003.not_proof; checks CriterionLinks.mem_disallowed, CriterionLinks.allows_modelChecked, CriterionLinks.allows_proved
run_cmd do
  let env ← Lean.getEnv
  let disallowed := (disallowedLinks (coverCriteria env) (coverLinks env)).map fun (c, l) => (c.fullName, l.decl)
  unless disallowed == #[(`COVER_001.fourth, `CoverTest.turn_on), (`COVER_003.with_theorem, `cover_first)] do
    Lean.throwError m!"unexpected links that their levels do not allow: {disallowed}"

-- What a level allows, checked with every kind of link.
-- kukw: tests TRACE_003.outside_model; checks CriterionLinks.allows_modelChecked
#guard allows .modelChecked (.property #[]) && allows .modelChecked .modelDeclaration &&
  !allows .modelChecked .theorem && !allows .modelChecked .modelTheorem
-- kukw: tests TRACE_003.not_proof; checks CriterionLinks.allows_proved, CriterionLinks.not_allows_proved_property
#guard allows .proved .theorem && allows .proved (.temporal #[] #[]) && !allows .proved (.property #[]) &&
  !allows .proved .modelDeclaration
-- kukw: tests TRACE_003.model_theorem; checks CriterionLinks.not_allows_proved_modelTheorem
#guard !allows .proved .modelTheorem
#guard [Linked.theorem, .modelTheorem, .property #[], .temporal #[] #[], .modelDeclaration].all fun k => allows .tested k && allows .untested k

-- The report names each criterion and each link that the check finds, then
-- the reports of the comments and of the implementation follow.
-- kukw: tests TRACE_003.report, TRACE_003.reported, TRACE_003.no_property, TRACE_003.outside_model, TRACE_003.not_proof
run_cmd do
  let env ← Lean.getEnv
  let criteria := coverCriteria env
  let links := coverLinks env
  let result : Result := {
    provedCount := 3, modelCheckedCount := 4
    unlinked := unlinkedCriteria criteria links
    withoutProperty := criteriaWithoutProperty criteria links
    disallowed := disallowedLinks criteria links
    comments := TraceCommentCheck.check env (some #[testFile])
    implementation := { criterionCount := 8, criteria := #[COVER_001.third] } }
  let expected := "\n".intercalate [
    "Checked the links to 3 criteria at proved and 4 criteria at modelChecked.",
    "error: COVER_001.third is at proved, but no spec links to it with `formalizes`",
    "error: COVER_003.only_action is at modelChecked, but no property of a Veil model is linked to it inside its model",
    "error: COVER_003.nothing_linked is at modelChecked, but no property of a Veil model is linked to it inside its model",
    "error: COVER_001.fourth is at proved, but it links CoverTest.turn_on, which is neither a theorem nor a temporal property of a Veil model linked inside its model with its formula",
    "error: COVER_003.with_theorem is at modelChecked, but it links cover_first, which is not a declaration of a Veil model linked inside that model",
    "Checked 1 trace link comment in 1 file, and the tests of 1 criterion at tested.",
    "Checked the implementation of 8 criteria at modelChecked or proved and of 0 terms with a declaration.",
    "error: COVER_001.third is at proved, but no implementation follows a predicate, a function or an action that its propositions write, or an action of a model whose property writes none, with `follows`"] ++ "\n"
  unless result.report == expected do
    Lean.throwError m!"unexpected report:\n{result.report}"

-- The check fails when it finds anything, or when the check of the comments or
-- that of the implementation reports something, and passes only when none finds
-- anything. Without comments, every formalized criterion lacks an implementation, and
-- no other one does.
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
run_cmd do
  let env ← Lean.getEnv
  let withoutTest := check env (some #[])
  unless !withoutTest.isOk && withoutTest.comments.problems.contains (.missingTest `COVER_001.second) &&
      !withoutTest.implementation.criteria.contains COVER_001.second &&
      !withoutTest.implementation.criteria.isEmpty do
    Lean.throwError m!"unexpected result: {repr withoutTest.comments.problems}"
  let notConfigured := check env none
  unless !notConfigured.isOk && notConfigured.comments.problems.contains (.missingTest `COVER_001.second) &&
      notConfigured.implementation.criteria == withoutTest.implementation.criteria do
    Lean.throwError m!"unexpected result: {repr notConfigured.comments.problems}"

#guard (({ comments := { fileCount := some 0 } } : Result).report) ==
  "Checked the links to 0 criteria at proved and 0 criteria at modelChecked.\nChecked 0 trace link comments in 0 files, and the tests of 0 criteria at tested.\nChecked the implementation of 0 criteria at modelChecked or proved and of 0 terms with a declaration.\nNo problems found.\n"
#guard (({ provedCount := 1, modelCheckedCount := 1, comments := { fileCount := some 0 } } : Result).report) ==
  "Checked the links to 1 criterion at proved and 1 criterion at modelChecked.\nChecked 0 trace link comments in 0 files, and the tests of 0 criteria at tested.\nChecked the implementation of 0 criteria at modelChecked or proved and of 0 terms with a declaration.\nNo problems found.\n"
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
#guard !({ comments := { problems := #[.missingTest `COVER_001.second] } } : Result).isOk &&
  !({ unlinked := #[COVER_001.third] } : Result).isOk &&
  !({ withoutProperty := #[COVER_003.only_action] } : Result).isOk &&
  !({ disallowed := #[(COVER_001.fourth, default)] } : Result).isOk &&
  !({ ranges := #[.noCode "a" 1] } : Result).isOk &&
  !({ implementation := { criteria := #[COVER_001.second] } } : Result).isOk && ({} : Result).isOk
