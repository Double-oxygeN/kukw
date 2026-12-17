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
that they do not stay in this module, whose axioms `KukwTest.Axioms` checks.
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
  acceptance
    /-- There is at most one leader. -/
    criterion one_leader formalized
      shall "do what it states"

/-- The system shall elect a leader only when there is none. -/
requirement AXIOM_002 where
  title := "Elect only without a leader"
  formalLevel := .modelChecked
  acceptance
    /-- A leader is elected only when there is none. -/
    criterion elect_without_leader formalized
      shall "do what it states"

/-- The system shall do something that no spec formalizes yet. -/
requirement AXIOM_003 where
  title := "Not linked yet"
  formalLevel := .proved
  acceptance
    /-- Something is done. -/
    criterion it_is_done formalized
      shall "do what it states"

/-- The system shall do something that a theorem proved by hand formalizes. -/
requirement AXIOM_004 where
  title := "Proved by hand"
  formalLevel := .proved
  acceptance
    /-- Something holds. -/
    criterion holds formalized
      shall "do what it states"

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

/-- Declares the requirement `id` to be proved, with the criterion `<id>.c`. -/
meta def declareProved (id : String) (level := ".proved") : CommandElabM Unit :=
  elabText s!"/-- The system shall do something. -/\nrequirement {id} where\n  title := \"x\"\n  formalLevel := {level}\n  acceptance\n    /-- Something. -/\n    criterion c formalized\n      shall \"do it\""

/-- The names of `decls` as written, sorted. -/
meta def userNames (decls : Array Name) : Array Name :=
  (decls.map privateToUserName).qsort Name.lt

/--
The unproved requirements of `result`, with the names of their declarations as
written: the declarations that are not proofs, the properties linked outside
their models with the models, the properties without verification conditions,
the missing theorems and the theorems that depend on `sorryAx`.
-/
meta def unprovedNames (result : Result) :
    Array (Name × Array Name × Array (Name × Name) × Array Name × Array Name × Array Name) :=
  result.unproved.map fun req =>
    (req.requirementId, userNames req.notProofs,
      req.outsideModel.map (fun (decl, model) => (privateToUserName decl, privateToUserName model)),
      userNames req.withoutConditions,
      userNames req.missingTheorems, userNames req.withSorry)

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
formalizes AXIOM_002.elect_without_leader with elect, single_leader

-- A property linked before `#gen_spec` has no verification conditions, so it is
-- not a proof.
-- kukw: tests TRACE_002.missing_proof; checks RequirementProofs.not_complete_of_proof_nil
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_009"
  elabText "formalizes AXIOM_009.c with single_leader"
  let result ← checkThisModule
  unless unprovedNames result == #[(`AXIOM_009, #[], #[], #[`AxiomTest.single_leader], #[], #[])] do
    throwError "unexpected result: {repr result}"

#gen_spec

#guard_msgs (drop info) in
#check_invariants

#gen_theorems

-- A property is linked inside its model, after `#gen_theorems`.
formalizes AXIOM_001.one_leader with single_leader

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

-- Without `#gen_theorems`, the theorems of the proof of a property do not exist.
-- kukw: tests TRACE_002.missing_proof, TRACE_002.veil_proof; checks RequirementProofs.not_complete_of_missing, RequirementProofs.mem_proof
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_008"
  elabText "formalizes AXIOM_008.c with r_excluded"
  let result ← checkThisModule
  let missing := userNames #[`UnprovenTest.initializer_doesNotThrow, `UnprovenTest.initializer_r_excluded,
    `UnprovenTest.keep_doesNotThrow, `UnprovenTest.keep_r_excluded]
  unless unprovedNames result == #[(`AXIOM_008, #[], #[], #[], missing, #[])] do
    throwError "unexpected result: {repr result}"

end UnprovenTest

-- A model whose verification conditions are trusted to the SMT solver, so that
-- the theorems of its proofs depend on `sorryAx`.
set_option veil.smt.trust true

veil module TrustedTest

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

#guard_msgs (drop warning) in
#gen_theorems

-- kukw: tests TRACE_002.sorry_found, TRACE_002.veil_proof; checks RequirementProofs.not_complete_of_sorry, RequirementProofs.mem_proof
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_010"
  elabText "formalizes AXIOM_010.c with r_excluded"
  let result ← checkThisModule
  let withSorry := userNames #[`TrustedTest.initializer_r_excluded, `TrustedTest.keep_r_excluded]
  unless unprovedNames result == #[(`AXIOM_010, #[], #[], #[], #[], withSorry)] do
    throwError "unexpected result: {repr result}"

-- A property linked inside another model is linked outside its own model.
-- kukw: tests TRACE_002.not_proof; checks RequirementProofs.not_complete_other
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_012"
  elabText "formalizes AXIOM_012.c with AxiomTest.single_leader"
  let result ← checkThisModule
  unless unprovedNames result == #[(`AXIOM_012, #[], #[(`AxiomTest.single_leader, `AxiomTest)], #[], #[], #[])] do
    throwError "unexpected result: {repr result}"

end TrustedTest

set_option veil.smt.trust false

-- A model with a trusted invariant, which Veil assumes and does not check.
veil module AssumedTest

type node
relation r : node → Bool

#gen_state

after_init {
  r N := false
}

action keep {
  pure ()
}

trusted invariant [r_assumed] r N ∨ ¬ r N

#guard_msgs (drop warning) in
#gen_spec

-- Inside its model, a trusted invariant is not a property.
-- kukw: tests TRACE_002.not_proof; checks RequirementProofs.not_complete_other
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_013"
  elabText "formalizes AXIOM_013.c with r_assumed"
  let result ← checkThisModule
  unless unprovedNames result == #[(`AXIOM_013, #[`AssumedTest.r_assumed], #[], #[], #[], #[])] do
    throwError "unexpected result: {repr result}"

end AssumedTest

-- Outside its model, a trusted invariant cannot be told apart from a property,
-- so the report says what a proof is, and does not call it a property.
-- kukw: tests TRACE_002.not_proof; checks RequirementProofs.not_complete_other
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_014"
  elabText "formalizes AXIOM_014.c with AssumedTest.r_assumed"
  let result ← checkThisModule
  unless unprovedNames result == #[(`AXIOM_014, #[], #[(`AssumedTest.r_assumed, `AssumedTest)], #[], #[], #[])] do
    throwError "unexpected result: {repr result}"
  unless (result.report.splitOn "\n").contains "error: AXIOM_014 is to be proved, but it links AssumedTest.r_assumed, declared in Veil model AssumedTest, outside the model: a property (an invariant or a safety property) is a proof only when it is linked inside its model, after `#gen_theorems`" do
    throwError "unexpected report:\n{result.report}"

/-- A theorem proved by hand. -/
public theorem HandProof.holds : True := trivial
formalizes AXIOM_004.holds as True with HandProof.holds

-- A requirement to be proved is proved by its linked theorems and by the
-- theorems of the verification conditions of its linked properties, when they
-- exist and do not depend on `sorryAx`. A requirement that no spec links to is
-- not checked, and a requirement below "proved" may link actions.
-- kukw: tests TRACE_002.veil_proof, TRACE_002.report; checks RequirementProofs.mem_proof, RequirementProofs.complete_property
run_cmd do
  let result ← checkThisModule
  unless result.isOk do
    throwError "unexpected problems:\n{result.report}"
  let expected := #[
    (`AXIOM_001, #[ProofPart.property `AxiomTest.single_leader 4]),
    (`AXIOM_004, #[ProofPart.theorem `HandProof.holds])
  ]
  unless result.proved == expected do
    throwError "unexpected proved requirements: {repr result.proved}"
  unless (result.report.splitOn "\n").contains
      "AXIOM_001 is proved by property AxiomTest.single_leader (4 theorems), without sorryAx." do
    throwError "unexpected report:\n{result.report}"

-- A linked theorem that depends on `sorryAx`, also through another theorem, makes
-- the proof incomplete.
-- kukw: tests TRACE_002.sorry_found; checks RequirementProofs.not_complete_theorem_sorry
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  addTheoremWithSorry `AxiomTest.unfinished
  elabText "theorem AxiomTest.uses_unfinished : True := AxiomTest.unfinished"
  declareProved "AXIOM_005"
  elabText "formalizes AXIOM_005.c as True with AxiomTest.uses_unfinished"
  let result ← checkThisModule
  unless unprovedNames result == #[(`AXIOM_005, #[], #[], #[], #[], #[`AxiomTest.uses_unfinished])] &&
      result.disallowedAxioms.isEmpty do
    throwError "unexpected result: {repr result}"

-- Every link is checked: a property linked before `#gen_spec`, without
-- verification conditions, fails the check also when the same property is
-- linked again after `#gen_theorems`.
-- kukw: tests TRACE_002.missing_proof; checks RequirementProofs.not_complete_of_proof_nil, RequirementProofs.passes_proved
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_011"
  let some complete := (traceLinks (← getEnv)).find? (·.requirementId == `AXIOM_001)
    | throwError "the link of AXIOM_001 is not recorded"
  let link : TraceLink := { complete with requirementId := `AXIOM_011, criterion := `AXIOM_011.c }
  modifyEnv (traceLinkExt.addEntry · { link with modelProof := some #[] })
  modifyEnv (traceLinkExt.addEntry · link)
  let result ← checkThisModule
  unless unprovedNames result == #[(`AXIOM_011, #[], #[], #[`AxiomTest.single_leader], #[], #[])] do
    throwError "unexpected result: {repr result}"

-- Below the formal level "proved", a proof may depend on `sorryAx`.
-- kukw: tests TRACE_002.below_proved; checks RequirementProofs.passes_of_ne_proved
/-- warning: declaration uses `sorry` -/
#guard_msgs in
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_006" ".modelChecked"
  addTheoremWithSorry `Draft.unfinished
  elabText "formalizes AXIOM_006.c as True with Draft.unfinished"
  let result ← checkThisModule
  unless result.isOk do
    throwError "unexpected problems:\n{result.report}"

-- A requirement to be proved is not proved by an action, a definition of a
-- model, or a property linked outside its model, even when Veil has added
-- theorems that mention them, such as their equation lemmas. The report says
-- that a property is linked outside its model, and names the model, but not for
-- the state or the theory of a model, which are not properties.
-- kukw: tests TRACE_002.not_proof; checks RequirementProofs.not_complete_other
run_cmd withoutModifyingEnv do
  declareProved "AXIOM_007"
  elabText "formalizes AXIOM_007.c with AxiomTest.single_leader, AxiomTest.elect"
  elabText "formalizes AXIOM_007.c with UnprovenTest.r_excluded, UnprovenTest.keep, UnprovenTest.Init"
  elabText "formalizes AXIOM_007.c with UnprovenTest.State, UnprovenTest.Theory"
  let result ← checkThisModule
  let notProofs := userNames #[`AxiomTest.elect, `UnprovenTest.keep, `UnprovenTest.Init,
    `UnprovenTest.State, `UnprovenTest.Theory]
  let outsideModel := #[(`AxiomTest.single_leader, `AxiomTest), (`UnprovenTest.r_excluded, `UnprovenTest)]
  unless unprovedNames result == #[(`AXIOM_007, notProofs, outsideModel, #[], #[], #[])] do
    throwError "unexpected result: {repr result}"
  let lines := result.report.splitOn "\n"
  unless lines.contains "error: AXIOM_007 is to be proved, but it links AxiomTest.single_leader, declared in Veil model AxiomTest, outside the model: a property (an invariant or a safety property) is a proof only when it is linked inside its model, after `#gen_theorems`" &&
      lines.contains "error: AXIOM_007 is to be proved, but it links AxiomTest.elect, which is neither a theorem nor a property of a Veil model" do
    throwError "unexpected report:\n{result.report}"

-- The decision for each requirement, checked with representative values.
-- kukw: tests TRACE_002.veil_proof; checks RequirementProofs.complete_property
#guard (LinkedDecl.property #[(`a, some false), (`b, some false)]).isCompleteProof
-- kukw: tests TRACE_002.missing_proof; checks RequirementProofs.not_complete_of_proof_nil, RequirementProofs.not_complete_of_missing
#guard !(LinkedDecl.property #[]).isCompleteProof &&
  !(LinkedDecl.property #[(`a, some false), (`b, none)]).isCompleteProof
-- kukw: tests TRACE_002.sorry_found; checks RequirementProofs.not_complete_theorem_sorry, RequirementProofs.not_complete_of_sorry, RequirementProofs.passes_proved
#guard !(LinkedDecl.theorem true).isCompleteProof &&
  !(LinkedDecl.property #[(`a, some true)]).isCompleteProof &&
  !proofsPass .proved [.theorem false, .theorem true]
-- kukw: tests TRACE_002.not_proof; checks RequirementProofs.not_complete_other, RequirementProofs.passes_proved
#guard !LinkedDecl.other.isCompleteProof && !proofsPass .proved [.theorem false, .other]
-- kukw: tests TRACE_002.below_proved; checks RequirementProofs.passes_of_ne_proved
#guard proofsPass .modelChecked [.other, .theorem true, .property #[]] && proofsPass .none [.other]
-- A requirement to be proved whose linked declarations are all complete proofs passes.
-- kukw: tests TRACE_002.missing_proof, TRACE_002.not_proof, TRACE_002.sorry_found; checks RequirementProofs.passes_proved
#guard proofsPass .proved [] && proofsPass .proved [.theorem false, .property #[(`a, some false)]]

-- The modules of the formal base, whose declarations are checked.
-- kukw: tests CHECK_001.checked_declarations; checks DeclarationAxioms.isChecked_iff
#guard isFormalBaseModule `Requirements && isFormalBaseModule `Requirements.Trace &&
  isFormalBaseModule `Specs && isFormalBaseModule `Specs.Foo.Bar
-- kukw: tests CHECK_001.checked_declarations; checks DeclarationAxioms.isChecked_iff
#guard !isFormalBaseModule `Kukw.Requirement && !isFormalBaseModule `Veil &&
  !isFormalBaseModule `RequirementsX && !isFormalBaseModule `SpecsX.Foo &&
  !isFormalBaseModule `Foo.Specs && !isFormalBaseModule .anonymous

-- The axioms that a checked declaration may depend on.
-- kukw: tests CHECK_001.allowed_axioms; checks DeclarationAxioms.allowed_iff
#guard isAllowedAxiom ``propext && isAllowedAxiom ``Classical.choice && isAllowedAxiom ``Quot.sound &&
  isAllowedAxiom ``sorryAx
-- kukw: tests CHECK_001.allowed_axioms; checks DeclarationAxioms.allowed_iff
#guard !isAllowedAxiom `Lean.ofReduceBool && !isAllowedAxiom `Lean.trustCompiler && !isAllowedAxiom `ownAxiom

-- An axiom of the project is reported, and so is a declaration that brings in an
-- axiom from outside the checked declarations, but not the declarations that
-- depend on it through a checked declaration.
-- kukw: tests CHECK_001.allowed_axioms, CHECK_001.own_axioms, CHECK_001.report; checks DeclarationAxioms.mem_reported, DeclarationAxioms.mem_ownAxioms, DeclarationAxioms.exists_ownAxioms_of_not_allowed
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
  let lines := result.report.splitOn "\n"
  unless lines.contains "error: ownAxiom is an axiom; only Lean's standard axioms and sorryAx are allowed" &&
      lines.any (fun line => line.startsWith "error: nativeFact uses native_decide, which adds the axiom nativeFact._native.native_decide.ax_") &&
      !lines.contains "No problems found." do
    throwError "unexpected report:\n{result.report}"

-- Names are ordered as the report shows them: component by component, a name
-- before the names that it is a prefix of, and private names without their module.
-- kukw: tests CHECK_001.report
#guard userNameLt `twiceNative._native.native_decide.ax_1_1 `zAxiom && userNameLt `Specs `Specs.a &&
  userNameLt `Specs.b `Specs.c.a && !userNameLt `zAxiom `twiceNative && !userNameLt `a `a
-- kukw: tests CHECK_001.report
#guard userNameLt (.str (.num `_private.Specs.Foo 0) "b") `c && userNameLt `a (.str (.num `_private.Specs.Foo 0) "b")

-- The declaration and the tactic of an axiom that a tactic such as
-- `native_decide` adds, as Lean names these axioms.
-- kukw: tests CHECK_001.report
#guard nativeAxiomOrigin? `nat._native.native_decide.ax_1_1 == some (`nat, `native_decide)
-- kukw: tests CHECK_001.report
#guard nativeAxiomOrigin? `Foo.bar._native.bv_decide.ax_2 == some (`Foo.bar, `bv_decide)
-- kukw: tests CHECK_001.report
#guard nativeAxiomOrigin? `viaDecideNative._native.decide.ax_1_1 == some (`viaDecideNative, `decide) &&
  nativeTacticText `decide == "decide +native" && nativeTacticText `native_decide == "native_decide"
-- kukw: tests CHECK_001.report
#guard nativeAxiomOrigin? `projAx == none && nativeAxiomOrigin? `nat._native.native_decide.decl_1 == none &&
  nativeAxiomOrigin? `_native.native_decide.ax_1 == none && nativeAxiomOrigin? `nat._native.ax_1 == none

-- The axioms that `native_decide` adds for one theorem are reported in one line
-- about the theorem. A declaration that brings in an axiom from outside the
-- checked declarations is reported with the axiom, and with the theorem that
-- `native_decide` added it for. An axiom that depends on an axiom outside the
-- checked declarations is reported as an axiom with it. The lines are in the
-- order of the names that they start with, also for a private declaration.
-- kukw: tests CHECK_001.allowed_axioms, CHECK_001.own_axioms, CHECK_001.report; checks DeclarationAxioms.mem_reported, DeclarationAxioms.mem_ownAxioms
run_cmd withoutModifyingEnv do
  for name in [`zAxiom, `aAxiom, `outsideAxiom] do
    liftCoreM <| addDecl (.axiomDecl { name, levelParams := [], «type» := mkConst ``True, isUnsafe := false })
  elabText "theorem twiceNative : 2 + 2 = 4 ∧ 3 + 3 = 6 := ⟨by native_decide, by native_decide⟩"
  elabText "theorem outsideFact : 2 + 2 = 4 := by native_decide"
  elabText "theorem viaDecideNative : 3 + 3 = 6 := by decide +native"
  elabText "theorem usesOutside : True ∧ 2 + 2 = 4 := ⟨outsideAxiom, outsideFact⟩"
  elabText "private theorem mPrivate : True := outsideAxiom"
  liftCoreM <| addDecl (.axiomDecl { name := `innerAxiom, levelParams := [], «type» := mkSort .zero, isUnsafe := false })
  liftCoreM <| addDecl (.axiomDecl { name := `outerAxiom, levelParams := [], «type» := mkConst `innerAxiom, isUnsafe := false })
  let env ← getEnv
  -- `outsideAxiom`, `outsideFact` and `innerAxiom` stand for declarations
  -- outside the formal base. `outerAxiom` depends on `innerAxiom` through its type.
  let result := check env fun decl =>
    isInCurrentModule env decl &&
      ![`outsideAxiom, `outsideFact, `innerAxiom].any (·.isPrefixOf (privateToUserName decl))
  let errors := (result.report.splitOn "\n").filter (·.startsWith "error: ")
  let allowed := "; only Lean's standard axioms and sorryAx are allowed"
  let expected := [
    s!"error: aAxiom is an axiom{allowed}",
    s!"error: mPrivate depends on the axiom outsideAxiom{allowed}",
    s!"error: outerAxiom is an axiom and depends on the axiom innerAxiom{allowed}",
    s!"error: twiceNative uses native_decide, which adds the axioms twiceNative._native.native_decide.ax_1_1, twiceNative._native.native_decide.ax_1_2{allowed}",
    s!"error: usesOutside depends on the axioms outsideAxiom, outsideFact._native.native_decide.ax_1_1 (from native_decide in outsideFact){allowed}",
    s!"error: viaDecideNative uses decide +native, which adds the axiom viaDecideNative._native.decide.ax_1_1{allowed}",
    s!"error: zAxiom is an axiom{allowed}"]
  unless errors == expected do
    throwError "unexpected report:\n{result.report}"
  unless (result.disallowedAxioms.map (privateToUserName ·.decl)).toList ==
      [`aAxiom, `mPrivate, `outerAxiom, `twiceNative._native.native_decide.ax_1_1, `twiceNative._native.native_decide.ax_1_2,
        `usesOutside, `viaDecideNative._native.decide.ax_1_1, `zAxiom] do
    throwError "unexpected order: {repr result.disallowedAxioms}"

-- When the axioms that a tactic added for a theorem bring in other axioms from
-- outside the checked declarations, the line about the theorem names them too.
-- kukw: tests CHECK_001.report
#guard ({ disallowedAxioms := #[
      { decl := `t._native.native_decide.ax_1_1, axioms := #[`outsideAxiom, `t._native.native_decide.ax_1_1] },
      { decl := `t._native.native_decide.ax_1_2,
        axioms := #[`outsideFact._native.native_decide.ax_1_1, `t._native.native_decide.ax_1_2] }] } : Result).report ==
  "Checked the axioms of 0 declarations.\n" ++
  "error: t uses native_decide, which adds the axioms t._native.native_decide.ax_1_1, t._native.native_decide.ax_1_2 " ++
  "and brings in the axioms outsideAxiom, outsideFact._native.native_decide.ax_1_1 (from native_decide in outsideFact); " ++
  "only Lean's standard axioms and sorryAx are allowed\n"
