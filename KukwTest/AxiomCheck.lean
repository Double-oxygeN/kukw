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
formalizes AXIOM_001 with single_leader
formalizes AXIOM_002 with elect

#gen_spec

#guard_msgs (drop info) in
#check_invariants

#gen_theorems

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

-- A requirement to be proved is proved when the theorems of its model are about
-- the linked properties and do not depend on `sorryAx`, or when the linked
-- declaration is a theorem. A requirement that no spec links to is not checked,
-- and a requirement below "proved" may link an action.
run_cmd do
  let result ← checkThisModule
  unless result.isOk do
    throwError "unexpected problems:\n{result.report}"
  let proved := result.proved.map (·.1)
  unless proved == #[`AXIOM_001, `AXIOM_004] do
    throwError "unexpected proved requirements: {proved}"
  let userNames (decls : Array Name) := decls.map privateToUserName
  unless result.proved.any fun (id, proof) => id == `AXIOM_004 && userNames proof == #[`HandProof.holds] do
    throwError "the proof of AXIOM_004 is not the linked theorem: {repr result.proved}"
  unless result.proved.all fun (_, proof) => !proof.isEmpty do
    throwError "a proved requirement has no theorems: {repr result.proved}"

-- A theorem of the model that depends on `sorryAx` makes the proofs of the
-- requirements that link into the model incomplete.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  addTheoremWithSorry `AxiomTest.unfinished
  let result ← checkThisModule
  let expected : Array UnprovedRequirement := #[
    { requirementId := `AXIOM_001, withoutTheorems := #[], withSorry := #[`AxiomTest.unfinished] }
  ]
  unless result.unproved == expected && result.disallowedAxioms.isEmpty do
    throwError "unexpected result: {repr result}"

-- Below the formal level "proved", a proof may depend on `sorryAx`.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  elabText "/-- The system shall do something that is model-checked. -/\n\
    requirement AXIOM_005 where title := \"Model-checked\"; formalLevel := .modelChecked"
  elabText "def Draft.p : Prop := True"
  elabText "formalizes AXIOM_005 with Draft.p"
  addTheoremWithSorry `Draft.unfinished
  let result ← checkThisModule
  unless result.isOk do
    throwError "unexpected problems:\n{result.report}"

-- A linked declaration that no theorem of its model is about has no proof. A
-- theorem in the namespace of the declaration, such as an equation lemma, only
-- describes the declaration, and a theorem of another model does not count.
run_cmd withoutModifyingEnv do
  elabText "/-- The system shall do something that is not proved yet. -/\n\
    requirement AXIOM_006 where title := \"Not proved yet\"; formalLevel := .proved"
  elabText "def Bare.p : Prop := True"
  elabText "theorem Bare.p.unfold : Bare.p = True := rfl"
  elabText "theorem Other.about_p : Bare.p = True := rfl"
  elabText "formalizes AXIOM_006 with Bare.p"
  let result ← checkThisModule
  let unproved := result.unproved.map fun req =>
    (req.requirementId, req.withoutTheorems.map privateToUserName, req.withSorry)
  unless unproved == #[(`AXIOM_006, #[`Bare.p], #[])] do
    throwError "unexpected result: {repr result}"

-- A requirement to be proved links only theorems and properties, not an action,
-- even if the model has theorems about the action.
run_cmd withoutModifyingEnv do
  elabText "/-- The system shall do something that links an action. -/\n\
    requirement AXIOM_008 where title := \"Links an action\"; formalLevel := .proved"
  elabText "formalizes AXIOM_008 with AxiomTest.single_leader, AxiomTest.elect"
  elabText "formalizes AXIOM_008 with UnprovenTest.keep"
  let result ← checkThisModule
  let unproved := result.unproved.map fun req =>
    (req.requirementId, req.notProvable.map privateToUserName, req.withoutTheorems, req.withSorry)
  unless unproved == #[(`AXIOM_008, #[`AxiomTest.elect, `UnprovenTest.keep], #[], #[])] do
    throwError "unexpected result: {repr result}"

-- A model that is checked with `#check_invariants` alone has no theorem about its
-- properties, although Veil adds other theorems to its namespace.
run_cmd withoutModifyingEnv do
  elabText "/-- The system shall do something that is checked but not proved. -/\n\
    requirement AXIOM_007 where title := \"Checked only\"; formalLevel := .proved"
  elabText "formalizes AXIOM_007 with UnprovenTest.r_excluded"
  let result ← checkThisModule
  let unproved := result.unproved.map fun req =>
    (req.requirementId, req.withoutTheorems.map privateToUserName, req.withSorry)
  unless unproved == #[(`AXIOM_007, #[`UnprovenTest.r_excluded], #[])] do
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
