module

public import Veil
public import Kukw.TraceLink
public import Kukw.AxiomCheck
meta import Kukw.TraceLink
meta import Kukw.AxiomCheck

/-!
Tests for `Kukw.AxiomCheck`.
The area, the requirements and the models are fictional.

Declarations that the check rejects are added inside `withoutModifyingEnv`, so
that they do not stay in this module, which the check of this package checks too.
-/

set_option veil.smt.trust false
set_option veil.violationIsError true

open Lean Elab Command Kukw Kukw.AxiomCheck

/-- A fictional area for tests. -/
requirement_area AXIOM

/-- The system shall have at most one leader. -/
requirement AXIOM_001 where
  title := "One leader"
  formalLevel := .proved

/-- The system shall elect a leader only when there is none. -/
requirement AXIOM_002 where
  title := "Elect only without a leader"
  formalLevel := .modelChecked

/-- The system shall do something that no spec formalizes yet. -/
requirement AXIOM_003 where
  title := "Not linked yet"
  formalLevel := .proved

/-- The system shall do something that a theorem proved by hand formalizes. -/
requirement AXIOM_004 where
  title := "Proved by hand"
  formalLevel := .proved

veil module AxiomTest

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

safety [single_leader] leader N ∧ leader M → N = M
formalizes AXIOM_002 with elect, single_leader

#gen_spec

#guard_msgs (drop info) in
#check_invariants

#gen_theorems

-- The theorems that `#gen_theorems` adds for the verification conditions of the property.
formalizes AXIOM_001 with initializer_single_leader, elect_single_leader

end AxiomTest

-- A model that is checked, but whose proofs are not added as theorems.
veil module UnprovenTest

type node
relation r : node → Bool

#gen_state

after_init {
  r N := false
}

action keep {
  pure ()
}

invariant [r_excluded] r N ∨ ¬ r N

#gen_spec

#guard_msgs (drop info) in
#check_invariants

end UnprovenTest

/-- A theorem proved by hand. -/
theorem HandProof.holds : True := trivial
formalizes AXIOM_004 with HandProof.holds

/-- The result of `check` for the declarations of this module. -/
meta def checkThisModule : CommandElabM Result := do
  let env ← getEnv
  return check env (isInCurrentModule env)

/-- Adds the theorem `name : True`, whose proof depends on `sorryAx`. -/
meta def addTheoremWithSorry (name : Name) : CommandElabM Unit := liftCoreM do
  let prop := mkConst ``True
  addDecl (.thmDecl { name, levelParams := [], «type» := prop, value := mkApp2 (mkConst ``sorryAx [Level.zero]) prop (toExpr false) })

/-- Elaborates the command `cmd`, given as text so that its names are used as written. -/
meta def elabText (cmd : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command cmd with
  | .ok stx => elabCommand stx
  | .error msg => throwError msg

/-- The names of `decls` as written, sorted. -/
meta def userNames (decls : Array Name) : Array Name :=
  (decls.map privateToUserName).qsort Name.lt

-- A requirement to be proved is proved by the theorems linked to it, when they do
-- not depend on `sorryAx`. A requirement that no spec links to is not checked,
-- and a requirement below "proved" may link properties and actions.
run_cmd do
  let result ← checkThisModule
  unless result.isOk do
    throwError "unexpected problems:\n{result.report}"
  let proved := result.proved.map fun (id, proof) => (id, userNames proof)
  let expected := #[
    (`AXIOM_001, userNames #[`AxiomTest.initializer_single_leader, `AxiomTest.elect_single_leader]),
    (`AXIOM_004, #[`HandProof.holds])
  ]
  unless proved == expected do
    throwError "unexpected proved requirements: {proved}"

-- A linked theorem that depends on `sorryAx`, also through another theorem, makes
-- the proof incomplete.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  addTheoremWithSorry `AxiomTest.unfinished
  elabText "theorem AxiomTest.uses_unfinished : True := AxiomTest.unfinished"
  elabText "/-- The system shall do something that is not proved completely. -/\n\
    requirement AXIOM_005 where title := \"Not proved completely\"; formalLevel := .proved"
  elabText "formalizes AXIOM_005 with AxiomTest.uses_unfinished, AxiomTest.elect_single_leader"
  let result ← checkThisModule
  let unproved := result.unproved.map fun req =>
    (req.requirementId, userNames req.notTheorems, userNames req.withSorry)
  unless unproved == #[(`AXIOM_005, #[], #[`AxiomTest.uses_unfinished])] && result.disallowedAxioms.isEmpty do
    throwError "unexpected result: {repr result}"

-- Below the formal level "proved", a proof may depend on `sorryAx`.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabText "/-- The system shall do something that is model-checked. -/\n\
    requirement AXIOM_006 where title := \"Model-checked\"; formalLevel := .modelChecked"
  addTheoremWithSorry `Draft.unfinished
  elabText "formalizes AXIOM_006 with Draft.unfinished"
  let result ← checkThisModule
  unless result.isOk do
    throwError "unexpected problems:\n{result.report}"

-- A requirement to be proved is linked only to theorems. A property, an action or
-- another definition of a model is not a proof, even when Veil has added theorems
-- that mention it, such as its equation lemmas.
run_cmd withoutModifyingEnv do
  elabText "/-- The system shall do something that links what is not a proof. -/\n\
    requirement AXIOM_007 where title := \"Links what is not a proof\"; formalLevel := .proved"
  elabText "formalizes AXIOM_007 with AxiomTest.single_leader, AxiomTest.elect"
  elabText "formalizes AXIOM_007 with UnprovenTest.r_excluded, UnprovenTest.keep, UnprovenTest.Init"
  let result ← checkThisModule
  let unproved := result.unproved.map fun req =>
    (req.requirementId, userNames req.notTheorems, userNames req.withSorry)
  let notTheorems := userNames #[`AxiomTest.single_leader, `AxiomTest.elect,
    `UnprovenTest.r_excluded, `UnprovenTest.keep, `UnprovenTest.Init]
  unless unproved == #[(`AXIOM_007, notTheorems, #[])] do
    throwError "unexpected result: {repr result}"

-- An axiom of the project is reported, and so is a declaration that brings in an
-- axiom from outside the checked declarations, but not the declarations that
-- depend on it through a checked declaration.
run_cmd withoutModifyingEnv do
  liftCoreM <| addDecl (.axiomDecl { name := `ownAxiom, levelParams := [], «type» := mkConst ``False, isUnsafe := false })
  elabText "theorem usesOwnAxiom : False := ownAxiom"
  elabText "theorem nativeFact : 2 + 2 = 4 := by native_decide"
  elabText "theorem usesNativeFact : 2 + 2 = 4 := nativeFact"
  let result ← checkThisModule
  let reported := result.disallowedAxioms.map (privateToUserName ·.decl)
  unless result.disallowedAxioms.any (· == { decl := `ownAxiom, axioms := #[`ownAxiom] }) do
    throwError "the axiom of the project is not reported: {repr result.disallowedAxioms}"
  unless reported.any (`nativeFact).isPrefixOf do
    throwError "the use of native_decide is not reported: {repr result.disallowedAxioms}"
  if reported.contains `usesOwnAxiom || reported.contains `usesNativeFact then
    throwError "a declaration that depends on a reported one is reported: {repr result.disallowedAxioms}"
  if result.isOk then
    throwError "the check passed"
