module

public import Veil
public import Kukw.TraceLink
public import KukwTest.Requirement
public import KukwTest.TraceLink.Imported
public import KukwTest.VeilNames.Stand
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
  acceptance
    /-- There is at most one leader. -/
    criterion one_leader modelChecked
      shall "do what it states"
    /-- A leader is elected only when there is none. -/
    criterion elect_without_leader modelChecked
      shall "do what it states"

/-- The successor of a number shall be greater than it. -/
requirement LINK_002 where
  title := "Greater successors"
  acceptance
    /-- The successor of a number is greater than it. -/
    criterion greater proved
      shall "do what it states"

veil module LinkTest

type node
relation leader : node → Bool

#gen_state

ghost relation has_leader := ∃ n, leader n

after_init {
  leader N := false
}

action elect (n : node) {
  require ∀ m, ¬ leader m
  leader n := true
}

safety [single_leader] leader N ∧ leader M → N = M
-- A property linked before `#gen_spec` has no verification conditions yet.
formalizes LINK_001.elect_without_leader with single_leader

#gen_spec

-- A property and an action are linked to a criterion by their names inside the model.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes LINK_001.one_leader with single_leader
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes LINK_001.elect_without_leader with elect
-- A ghost relation of the model is linked in the same way.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes LINK_001.elect_without_leader with has_leader
-- A criterion of a requirement declared in an imported module is linked in the same way.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes TEST_001.it_is_done with elect

end LinkTest

-- A declaration of a model is linked to a criterion only inside its model: a
-- property outside its model, and an action, which is seen as a definition there.
-- kukw: tests TRACE_001.rejects_definition
/-- error: 'LinkTest.single_leader' is declared in Veil model LinkTest: link it to a criterion inside the model -/
#guard_msgs in
formalizes LINK_001.one_leader with LinkTest.single_leader
-- kukw: tests TRACE_001.rejects_definition
/-- error: 'LinkTest.elect' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and a definition to a term of the glossary, `formalizes <term> with LinkTest.elect` -/
#guard_msgs in
formalizes LINK_001.one_leader with LinkTest.elect

-- A model with the other declarations whose text Veil keeps.
veil module TextTest

individual flag : Bool

#gen_state

assumption [always] True

after_init {
  flag := false
}

procedure helper {
  pure ()
}

transition toggle {
  flag' = flag
}

trusted invariant [kept] flag = true ∨ flag = false

#guard_msgs (drop warning) in
#gen_spec

-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes LINK_001.elect_without_leader with always, initializer, helper, toggle, kept

end TextTest

/-- A theorem proved by hand. -/
public theorem lt_succ' (n : Nat) : n < n + 1 := Nat.lt_succ_self n

-- A theorem is linked with the proposition that it proves. Only reducible
-- definitions are unfolded, such as `>` for `<`; implicit binders, the names of
-- bound variables and the notation of numbers do not matter.
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ n : Nat, n < Nat.succ n with lt_succ'
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ k : Nat, k + 1 > k with lt_succ'

-- A theorem of an imported module is linked in the same way.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links, TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ n : Nat, n < n + 1 with importedLtSucc

/-- A definition that the proposition of a link does not unfold. -/
@[expose] public def double (n : Nat) : Nat := n + n

/-- A theorem about the definition. -/
public theorem double_one : double 1 = 2 := rfl

-- The links are recorded with the full names of the criteria and the declarations.
-- A link to a property records the theorems of the verification conditions of
-- its model, except the alternatives in the style of transitions.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links, TRACE_002.veil_proof; checks RequirementProofs.mem_proof
run_cmd do
  let links := traceLinks (← Lean.getEnv)
  let find (criterion decl : Lean.Name) : Lean.Elab.Command.CommandElabM TraceLink := do
    let some link := links.find? fun l => l.criterion == criterion && l.decl == decl
      | Lean.throwError m!"trace link from {decl} to {criterion} is not recorded"
    return link
  let link : TraceLink ← find `LINK_001.one_leader `LinkTest.single_leader
  let proof := (link.modelProof.getD #[]).qsort Lean.Name.lt
  let expected := #[`LinkTest.elect_doesNotThrow, `LinkTest.elect_single_leader,
    `LinkTest.initializer_doesNotThrow, `LinkTest.initializer_single_leader].qsort Lean.Name.lt
  unless link.requirementId == `LINK_001 && proof == expected do
    Lean.throwError m!"the link to a property does not record its proof: {repr link}"
  let early : TraceLink ← find `LINK_001.elect_without_leader `LinkTest.single_leader
  unless early.modelProof == some #[] do
    Lean.throwError m!"a link before `#gen_spec` records a proof: {repr early}"
  let actionLink : TraceLink ← find `LINK_001.elect_without_leader `LinkTest.elect
  unless actionLink.modelProof.isNone && !actionLink.hasProposition do
    Lean.throwError m!"a link to an action records a proof: {repr actionLink}"
  let imported : TraceLink ← find `TEST_001.it_is_done `LinkTest.elect
  unless imported.requirementId == `TEST_001 do
    Lean.throwError m!"the link to an imported criterion is not recorded: {repr imported}"
  let theorem_ : TraceLink ← find `LINK_002.greater `lt_succ'
  unless theorem_.hasProposition && theorem_.modelProof.isNone do
    Lean.throwError m!"the link to a theorem is not recorded with its proposition: {repr theorem_}"
  let imported : TraceLink ← find `LINK_002.greater `importedLtSucc
  unless imported.hasProposition do
    Lean.throwError m!"the link to an imported theorem is not recorded with its proposition: {repr imported}"

-- A link records what it formalizes as the spec writes it: the proposition after
-- `as` of a theorem, the expression of a property of a Veil model linked inside
-- its model, or the declaration of an action of the model, and nothing for a
-- ghost relation, whose text Veil does not keep.
-- kukw: tests VIEW_001.formal_definitions
run_cmd do
  let links := traceLinks (← Lean.getEnv)
  let text (criterion decl : Lean.Name) : List (Option String) :=
    (links.filter fun l => l.criterion == criterion && l.decl == decl).toList.map (·.text)
  unless text `LINK_001.one_leader `LinkTest.single_leader == [some "leader N ∧ leader M → N = M"] do
    Lean.throwError m!"the expression of a property is not recorded: {text `LINK_001.one_leader `LinkTest.single_leader}"
  unless text `LINK_001.elect_without_leader `LinkTest.elect ==
      [some "action elect (n : node) {\n  require ∀ m, ¬ leader m\n  leader n := true\n}"] do
    Lean.throwError m!"the declaration of an action is not recorded: {text `LINK_001.elect_without_leader `LinkTest.elect}"
  unless text `LINK_001.elect_without_leader `LinkTest.has_leader == [none] do
    Lean.throwError m!"a text is recorded for a ghost relation: {text `LINK_001.elect_without_leader `LinkTest.has_leader}"
  -- The initializer, a procedure, a transition, an assumption and a trusted
  -- invariant are recorded with their declarations too.
  for (decl, expected) in [(`TextTest.always, "assumption [always] True"),
      (`TextTest.initializer, "after_init {\n  flag := false\n}"),
      (`TextTest.helper, "procedure helper {\n  pure ()\n}"),
      (`TextTest.toggle, "transition toggle {\n  flag' = flag\n}"),
      (`TextTest.kept, "trusted invariant [kept] flag = true ∨ flag = false")] do
    unless text `LINK_001.elect_without_leader decl == [some expected] do
      Lean.throwError m!"the declaration of {decl} is not recorded as written: {text `LINK_001.elect_without_leader decl}"
  unless text `LINK_002.greater `lt_succ' == [some "∀ n : Nat, n < Nat.succ n", some "∀ k : Nat, k + 1 > k"] do
    Lean.throwError m!"the propositions are not recorded as written: {text `LINK_002.greater `lt_succ'}"

-- kukw: tests TRACE_001.unresolved
/-- error: Unknown constant `LINK_001.no_such_criterion` -/
#guard_msgs in
formalizes LINK_001.no_such_criterion with LinkTest.single_leader

-- kukw: tests TRACE_001.unresolved
/-- error: 'LinkTest.single_leader' is not an acceptance criterion: name one as `<ID>.<name>`, declared with `requirement` -/
#guard_msgs in
formalizes LinkTest.single_leader with LinkTest.single_leader

-- kukw: tests TRACE_001.unresolved
/-- error: Unknown constant `LinkTest.no_such_property` -/
#guard_msgs in
formalizes LINK_001.one_leader with LinkTest.no_such_property

-- kukw: tests TRACE_001.rejects_other_link
/-- error: 'LINK_001' is a requirement: link one of its acceptance criteria, `LINK_001.<name>` -/
#guard_msgs in
formalizes LINK_001 with LinkTest.single_leader

-- `TEST_005` is withdrawn in `KukwTest.Requirement`.
-- kukw: tests REQ_002.no_link_to_withdrawn, TRACE_001.unresolved; checks RequirementIds.links_not_withdrawn
/-- error: requirement 'TEST_005' is withdrawn: a spec does not link to it -/
#guard_msgs in
formalizes TEST_005 with LinkTest.single_leader

-- kukw: tests REQ_002.no_link_to_withdrawn, TRACE_001.unresolved; checks RequirementIds.links_not_withdrawn
/-- error: requirement 'TEST_005' is withdrawn: a spec does not link to it -/
#guard_msgs in
formalizes TEST_005.it_is_done with LinkTest.single_leader

-- kukw: tests TRACE_001.proposition_checked
/--
error: theorem 'lt_succ'' does not prove the proposition: it proves
  ∀ (n : Nat), n < n + 1
-/
#guard_msgs in
formalizes LINK_002.greater as ∀ n : Nat, n ≤ n + 1 with lt_succ'

-- A proposition that holds only once a definition is unfolded does not state
-- what the theorem states.
-- kukw: tests TRACE_001.proposition_checked
/--
error: theorem 'double_one' does not prove the proposition: it proves
  double 1 = 2
-/
#guard_msgs in
formalizes LINK_002.greater as 2 = 2 with double_one

-- A proposition with holes states nothing, even when Lean could fill them from the theorem.
-- kukw: tests TRACE_001.proposition_checked
/-- error: the proposition has holes: state it in full, as theorem 'lt_succ'' states it -/
#guard_msgs in
formalizes LINK_002.greater as _ with lt_succ'

-- kukw: tests TRACE_001.proposition_checked
/-- error: the proposition has holes: state it in full, as theorem 'lt_succ'' states it -/
#guard_msgs in
formalizes LINK_002.greater as ∀ n : Nat, n < _ with lt_succ'

-- kukw: tests TRACE_001.rejects_other_link
/-- error: a link with `as` names one theorem, which proves the proposition: write one link for each proposition -/
#guard_msgs in
formalizes LINK_002.greater as ∀ n : Nat, n < n + 1 with lt_succ', lt_succ'

-- kukw: tests TRACE_001.proposition_needed
/-- error: 'LinkTest.single_leader' is a property of a Veil model: `as` states the formula of a temporal property, such as `□ ⌜ … ⌝`, in a link to a criterion to be proved -/
#guard_msgs in
formalizes LINK_002.greater as True with LinkTest.single_leader

-- kukw: tests TRACE_001.proposition_needed
/-- error: state the proposition that theorem 'lt_succ'' proves: `formalizes LINK_002.greater as <proposition> with lt_succ'` -/
#guard_msgs in
formalizes LINK_002.greater with lt_succ'

-- kukw: tests TRACE_001.proposition_needed
/-- error: state the proposition that theorem 'importedLtSucc' proves: `formalizes LINK_002.greater as <proposition> with importedLtSucc` -/
#guard_msgs in
formalizes LINK_002.greater with importedLtSucc

-- kukw: tests TRACE_001.proposition_needed
/-- error: 'importedOne' is not a theorem: `as` states the proposition that a theorem proves -/
#guard_msgs in
formalizes LINK_002.greater as 1 = 1 with importedOne

-- An axiom of an imported module is not a theorem either.
-- kukw: tests TRACE_001.proposition_needed
/-- error: 'propext' is not a theorem: `as` states the proposition that a theorem proves -/
#guard_msgs in
formalizes LINK_002.greater as ∀ {a b : Prop}, (a ↔ b) → a = b with propext

-- A definition is linked to no criterion, at any level: of this module, and of an
-- imported module, where it is seen as an axiom when its value is not exported.
-- kukw: tests TRACE_001.rejects_definition
/-- error: 'double' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and a definition to a term of the glossary, `formalizes <term> with double` -/
#guard_msgs in
formalizes TEST_001.it_is_done with double
-- kukw: tests TRACE_001.rejects_definition
/-- error: 'importedOne' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and a definition to a term of the glossary, `formalizes <term> with importedOne` -/
#guard_msgs in
formalizes LINK_002.greater with importedOne

/-! ## Links to terms

The terms `test_flag` and `test_set` are declared in `KukwTest.Requirement`. -/

-- A term is linked to what carries its meaning: definitions, also of an imported
-- module, types, constructors, and declarations of a Veil model outside it.
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links
formalizes test_flag with double, importedOne, Bool, Bool.true
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links
formalizes test_set with LinkTest.elect, LinkTest.has_leader

veil module TermTest

individual flag : Bool

#gen_state

ghost relation is_set := flag = true

after_init {
  flag := false
}

action set_flag {
  flag := true
}

safety [flag_bool] flag = true ∨ flag = false
trusted invariant [flag_kept] flag = true ∨ flag = false

-- A property or a trusted invariant is recognized also before `#gen_spec`.
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'TermTest.flag_bool' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_set' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_set with flag_bool

#guard_msgs (drop warning) in
#gen_spec

-- kukw: tests TRACE_006.accepts_link, TRACE_006.links
formalizes test_set with is_set, set_flag

-- kukw: tests TRACE_006.rejects_claim
/-- error: 'TermTest.flag_kept' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_set' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_set with flag_kept

end TermTest

-- The links to terms are recorded apart from those to criteria, with the full
-- names of the declarations, and with the text of an action linked inside its
-- model.
-- kukw: tests TRACE_006.links, VIEW_001.formal_definitions
run_cmd do
  let env ← Lean.getEnv
  let recorded (term : Lean.Name) := ((termLinks env).filter (·.term == term)).map fun l => (l.decl, l.text)
  unless recorded `test_flag == #[(`double, none), (`importedOne, none), (`Bool, none), (`Bool.true, none)] do
    Lean.throwError m!"the links to a term are not recorded: {recorded `test_flag}"
  unless recorded `test_set == #[(`LinkTest.elect, none), (`LinkTest.has_leader, none), (`TermTest.is_set, none),
      (`TermTest.set_flag, some "action set_flag {\n  flag := true\n}")] do
    Lean.throwError m!"the links to a term are not recorded: {recorded `test_set}"
  if (traceLinks env).any (·.criterion.isAtomic) then
    Lean.throwError "a link to a term is recorded as a link to a criterion"

-- One identifier is a term, also where it would name a criterion of an open namespace.
-- kukw: tests TRACE_006.one_identifier, TRACE_006.unresolved
/-- error: 'greater' is not a term of the glossary that is declared before it: this module does not import Requirements.Glossary, which declares the terms; an acceptance criterion is written `<ID>.<name>` -/
#guard_msgs in
open LINK_002 in
formalizes greater as ∀ n : Nat, n < n + 1 with lt_succ'

-- With the glossary, the message says how to declare the term.
-- kukw: tests TRACE_006.unresolved
/-- error: 'test_flg' is not a term of the glossary that is declared before it: declare it with `glossary_term test_flg` in the module Requirements.Glossary; an acceptance criterion is written `<ID>.<name>` -/
#guard_msgs in
in_glossary_module formalizes test_flg with double

-- kukw: tests TRACE_006.unresolved
/-- error: Unknown constant `no_such_definition` -/
#guard_msgs in
formalizes test_flag with no_such_definition

-- kukw: tests TRACE_006.rejects_other_link
/-- error: a link to a term has no `as`: a term states no proposition, so write `formalizes test_flag with <declaration>` -/
#guard_msgs in
formalizes test_flag as ∀ n : Nat, n < n + 1 with lt_succ'

-- A link to a term without `with`, or without a declaration, is not parsed.
-- kukw: tests TRACE_006.rejects_other_link
run_cmd do
  for src in ["formalizes test_flag", "formalizes test_flag with", "formalizes test_flag with double,",
      "formalizes test_flag, test_set with double"] do
    if (Lean.Parser.runParserCategory (← Lean.getEnv) `command src).toOption.isSome then
      Lean.throwError "'{src}' is parsed"

-- kukw: tests TRACE_006.rejects_claim
/-- error: 'lt_succ'' is a theorem, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_flag with lt_succ'
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'importedLtSucc' is a theorem, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_flag with importedLtSucc
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'LinkTest.single_leader' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_flag with LinkTest.single_leader

/-! ## The formulas of temporal properties -/

set_option veil.smt.trust false

veil module FormulaTest

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true
}

ghost relation is_set := flag

safety [flag_bool] flag = true ∨ flag = false

#gen_spec

temporal (only := verify) [flag_always] □ ⌜ flag = true ∨ flag = false ⌝

-- A property without a proof is not linked to a criterion to be proved.
-- kukw: tests TRACE_001.formula_proved
/-- error: 'FormulaTest.flag_always' is not proved: prove it with `prove_temporal_by [flag_always]` before the link -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

-- A theorem of the right name that states something else is not the proof.
-- kukw: tests TRACE_001.formula_proved
/-- error: 'FormulaTest.flag_always' is not proved: prove it with `prove_temporal_by [flag_always]` before the link -/
#guard_msgs in
run_cmd Lean.withoutModifyingEnv do
  Lean.Elab.Command.elabCommand (← `(theorem $(Lean.mkIdent `flag_always._proof) : True := trivial))
  Lean.Elab.Command.elabCommand (← `(formalizes $(Lean.mkIdent `LINK_002.greater)
    as □ ⌜ $(Lean.mkIdent `flag) = true ∨ $(Lean.mkIdent `flag) = false ⌝ with $(Lean.mkIdent `flag_always)))

prove_temporal_by [flag_always]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

-- Without a proof that every state has a next one, a formula may leave out states.
-- kukw: tests TRACE_001.progress_needed
/-- error: a formula speaks of infinite runs only, and nothing proves that every state of the model has a next one: prove it with `prove_progress_by` before the link -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

-- kukw: tests TRACE_001.progress_needed
/-- error: a formula speaks of infinite runs only, and nothing proves that every state of the model has a next one: prove it with `prove_progress_by` before the link -/
#guard_msgs in
run_cmd Lean.withoutModifyingEnv do
  Lean.Elab.Command.elabCommand (← `(theorem $(Lean.mkIdent `progress._proof) : True := trivial))
  Lean.Elab.Command.elabCommand (← `(formalizes $(Lean.mkIdent `LINK_002.greater)
    as □ ⌜ $(Lean.mkIdent `flag) = true ∨ $(Lean.mkIdent `flag) = false ⌝ with $(Lean.mkIdent `flag_always)))

-- The hypotheses of the proof are the assumptions and the invariants of the model.
-- kukw: tests TRACE_001.accepts_progress
prove_progress_by
  have _ := hass
  have _ := hinv
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.set_flag, ?_⟩
  simp only [NextTr, set_flag.ext.tr]
  exact ⟨_, rfl⟩

-- Veil's theorem assumes the invariants, which the verification conditions prove.
-- kukw: tests TRACE_001.formula_proved
/-- error: the invariants of the model are not proved: nothing proves the verification conditions FormulaTest.initializer_doesNotThrow, FormulaTest.set_flag_doesNotThrow, FormulaTest.initializer_flag_bool, FormulaTest.set_flag_flag_bool: run `#gen_theorems` before the link -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

-- Theorems of the right names that state something else prove no condition.
-- kukw: tests TRACE_001.formula_proved
/-- error: the invariants of the model are not proved: nothing proves the verification conditions FormulaTest.initializer_doesNotThrow, FormulaTest.set_flag_doesNotThrow, FormulaTest.initializer_flag_bool, FormulaTest.set_flag_flag_bool: run `#gen_theorems` before the link -/
#guard_msgs in
run_cmd Lean.withoutModifyingEnv do
  for name in [`initializer_doesNotThrow, `set_flag_doesNotThrow, `initializer_flag_bool, `set_flag_flag_bool] do
    Lean.Elab.Command.elabCommand (← `(theorem $(Lean.mkIdent name) : True := trivial))
  Lean.Elab.Command.elabCommand (← `(formalizes $(Lean.mkIdent `LINK_002.greater)
    as □ ⌜ $(Lean.mkIdent `flag) = true ∨ $(Lean.mkIdent `flag) = false ⌝ with $(Lean.mkIdent `flag_always)))

#gen_theorems

-- The formula is compared as Veil reads it, so the names of bound variables and
-- parentheses do not matter.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links, TRACE_001.formula_checked
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always
-- kukw: tests TRACE_001.accepts_link, TRACE_001.formula_checked
formalizes LINK_002.greater as (□ (⌜ (flag = true) ∨ flag = false ⌝)) with flag_always

-- Another formula is an error, also one that means the same.
-- kukw: tests TRACE_001.formula_checked
/-- error: the formula is not that of the temporal property 'FormulaTest.flag_always': write it as the property states it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = false ∨ flag = true ⌝ with flag_always
-- kukw: tests TRACE_001.formula_checked
/-- error: the formula is not that of the temporal property 'FormulaTest.flag_always': write it as the property states it -/
#guard_msgs in
formalizes LINK_002.greater as ◇ ⌜ flag = true ∨ flag = false ⌝ with flag_always

-- A formula that Veil cannot read is reported once, and nothing is linked.
-- kukw: tests TRACE_001.formula_checked
/-- error: Unbound uncapitalized variable: no_such_field -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ no_such_field = false ⌝ with flag_always

-- Veil finds the definitions of the model by their short names, so a formula is
-- not read in a namespace in which they may be others.
namespace Nested
-- kukw: tests TRACE_001.rejects_other_link
/-- error: a link with a formula is written directly in the Veil model FormulaTest, not in a namespace opened inside it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = false ⌝ with flag_always
/-- error: `prove_progress_by` is written directly in the Veil model FormulaTest, not in a namespace opened inside it -/
#guard_msgs in
prove_progress_by trivial
end Nested

-- Only a temporal property has a formula.
-- kukw: tests TRACE_001.formula_checked
/-- error: 'FormulaTest.flag_bool' is not a temporal property of the Veil model in which it is linked: a formula after `as` is that of a property declared with `temporal` -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_bool

-- At `proved`, a property needs its formula, and below it has none.
-- kukw: tests TRACE_001.formula_needed
/-- error: 'LINK_002.greater' is to be proved: link a temporal property of the model with its formula, `formalizes LINK_002.greater as <formula> with <property>`, not 'FormulaTest.flag_bool' alone -/
#guard_msgs in
formalizes LINK_002.greater with flag_bool
-- kukw: tests TRACE_001.formula_needed
/-- error: 'LINK_002.greater' is to be proved: link a temporal property of the model with its formula, `formalizes LINK_002.greater as <formula> with <property>`, not 'FormulaTest.flag_always' alone -/
#guard_msgs in
formalizes LINK_002.greater with flag_always
-- kukw: tests TRACE_001.formula_needed
/-- error: 'LINK_001.one_leader' is not to be proved, so a link to it states no formula: write `formalizes LINK_001.one_leader with <declaration>` -/
#guard_msgs in
formalizes LINK_001.one_leader as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

-- kukw: tests TRACE_001.rejects_other_link
/-- error: a link with `as` names one temporal property, whose formula it states: write one link for each -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always, flag_always

-- A temporal property states a claim, so it is not linked to a term.
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'FormulaTest.flag_always' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_flag with flag_always
-- kukw: tests TRACE_006.rejects_other_link
/-- error: a link to a term has no `as`: a term states no proposition, so write `formalizes test_flag with <declaration>` -/
#guard_msgs in
formalizes test_flag as □ ⌜ flag = true ⌝ with is_set

end FormulaTest

-- A temporal property is linked only inside its model.
-- kukw: tests TRACE_001.rejects_definition
/-- error: 'FormulaTest.flag_always' is declared in Veil model FormulaTest: link it to a criterion inside the model -/
#guard_msgs in
formalizes LINK_001.one_leader with FormulaTest.flag_always
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'FormulaTest.flag_always' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' what carries its meaning, such as a definition -/
#guard_msgs in
formalizes test_flag with FormulaTest.flag_always

-- The link records the formula as written and the theorems of the proof, and
-- leaves nothing of the comparison behind.
-- kukw: tests VIEW_001.formal_definitions, TRACE_001.links, TRACE_002.veil_proof
run_cmd do
  let env ← Lean.getEnv
  let links := (traceLinks env).filter (·.decl == `FormulaTest.flag_always)
  unless links.map (·.text) == #[some "□ ⌜ flag = true ∨ flag = false ⌝", some "(□ (⌜ (flag = true) ∨ flag = false ⌝))"] do
    Lean.throwError m!"unexpected links: {repr links}"
  unless links.all fun l => l.criterion == `LINK_002.greater && l.hasProposition &&
      l.temporalProof == some #[`FormulaTest.flag_always._proof, `FormulaTest.progress._proof] &&
      (l.modelProof.getD #[]).size == 4 do
    Lean.throwError m!"unexpected proofs: {repr links}"
  if env.contains (`FormulaTest ++ formulaName) then
    Lean.throwError "the definition of the formula after `as` is left behind"

-- In a model that gets stuck, a formula holds although a reachable state violates
-- it: here, `flag` becomes `true`. Its property cannot be linked.
veil module StuckTest

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  require flag = false
  flag := true
}

invariant [boolean] flag = true ∨ flag = false

#gen_spec

#gen_theorems

temporal (only := verify) [never_set] □ ⌜ flag = false ⌝
prove_temporal_by [never_set]
  tclear hInit hInv
  tmonotone
  unveil_temporal
  grind

-- kukw: tests TRACE_001.progress_needed
/-- error: a formula speaks of infinite runs only, and nothing proves that every state of the model has a next one: prove it with `prove_progress_by` before the link -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = false ⌝ with never_set

end StuckTest

-- Veil assumes a trusted invariant without a proof, here a wrong one.
veil module TrustingTest

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true
}

trusted invariant [wrong] flag = false
invariant [boolean] flag = true ∨ flag = false

#guard_msgs (drop warning) in
#gen_spec

temporal (only := verify) [never_set] □ ⌜ flag = false ⌝

-- kukw: tests TRACE_001.no_trusted_invariant
/-- error: Veil assumes the trusted invariant wrong of the model without a proof, so 'TrustingTest.never_set' is not proved: declare it with `invariant` -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = false ⌝ with never_set

end TrustingTest

/-- error: `prove_progress_by` is written inside a Veil model -/
#guard_msgs in
prove_progress_by trivial

-- A parameter of an action is a variable where Veil writes the names of the
-- properties, here `boolean`.
veil module CapturingParameterTest

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag (boolean : Bool) {
  flag := boolean
}

invariant [boolean] flag = true ∨ flag = false

#gen_spec

#gen_theorems

temporal (only := verify) [flag_always] □ ⌜ flag = true ∨ flag = false ⌝
prove_temporal_by [flag_always]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

-- kukw: tests TRACE_001.parameter_names
/-- error: the Veil model CapturingParameterTest has a parameter 'boolean' and a definition of the same name, so that a statement of the model may say something else than it seems to: give one of them another name -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

end CapturingParameterTest

-- Veil forgets an action when the scope in which it is declared ends, and proves the
-- invariants without it. A `procedure` that is lost still works.
veil module LostActionTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

set_option maxHeartbeats 400000 in
procedure clear (b : Bool) {
  flag b := false
}

action reset (b : Bool) {
  clear b
}

invariant [never] ¬ flag true

-- kukw: tests TRACE_001.accepts_link
formalizes LINK_001.one_leader with never

set_option maxHeartbeats 400000 in
action set_flag (b : Bool) {
  flag b := true
}

section
transition set_all {
  ∀ b, flag' b
}
end

namespace Inner
action set_other (b : Bool) {
  flag b := true
}
end Inner

-- kukw: tests TRACE_001.no_lost_declaration
/-- error: Veil has left 'LostActionTest.Inner.set_other', 'LostActionTest.set_all', 'LostActionTest.set_flag' out of the model LostActionTest, because the scope in which it is declared has ended: declare it directly in the model, not below `set_option … in` or `open … in`, or in a `section` or a `namespace` -/
#guard_msgs in
#gen_spec

#gen_theorems

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝
prove_temporal_by [never_set]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.rest, ?_⟩
  simp only [NextTr, rest.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.no_lost_declaration
/-- error: Veil has left 'LostActionTest.Inner.set_other', 'LostActionTest.set_all', 'LostActionTest.set_flag' out of the model LostActionTest, because the scope in which it is declared has ended: declare it directly in the model, not below `set_option … in` or `open … in`, or in a `section` or a `namespace` -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end LostActionTest

-- An action that Veil rejects is not in the model either, and `#guard_msgs` can drop
-- the error.
veil module RejectedActionTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

invariant [never] ¬ flag true

-- kukw: tests TRACE_001.accepts_link
formalizes LINK_001.one_leader with never

#guard_msgs (drop error) in
action set_flag (b : Bool) {
  flag b := true
  flag b := nothing
}

#gen_spec

#gen_theorems

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝
prove_temporal_by [never_set]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.rest, ?_⟩
  simp only [NextTr, rest.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model RejectedActionTest may say something else than its source seems to say, because there is an error for its command `action set_flag (b : Bool) {`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end RejectedActionTest

-- An error counts also when the source declares the same action correctly after it.
veil module CorrectedActionTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

#guard_msgs (drop error) in
action rest {
  flag B := nothing
}

action rest {
  flag B := flag B
}

invariant [never] ¬ flag true

-- Below `proved`, such a model is linked.
-- kukw: tests TRACE_001.accepts_link
formalizes LINK_001.one_leader with never

#gen_spec

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model CorrectedActionTest may say something else than its source seems to say, because there is an error for its command `action rest {`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end CorrectedActionTest

-- So does one for any other command, also for a second declaration.
veil module SecondInitTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

#guard_msgs (drop error) in
after_init {
  flag B := *
}

invariant [never] ¬ flag true

#gen_spec

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model SecondInitTest may say something else than its source seems to say, because there is an error for its command `after_init {`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end SecondInitTest

veil module SecondGhostTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

ghost relation low := ¬ flag true

#guard_msgs (drop error) in
ghost relation low := True

invariant [never] ¬ flag true

#gen_spec

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model SecondGhostTest may say something else than its source seems to say, because there is an error for its command `ghost relation low := True`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end SecondGhostTest

veil module ActionAsProcedureTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

#guard_msgs (drop error) in
action set_flag (b : Bool) {
  flag b := nothing
}

procedure set_flag (b : Bool) {
  flag b := true
}

invariant [never] ¬ flag true

#gen_spec

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model ActionAsProcedureTest may say something else than its source seems to say, because there is an error for its command `action set_flag (b : Bool) {`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end ActionAsProcedureTest

-- Veil forgets a `#gen_spec` in a `section` after it, and takes further actions then.
veil module ForgottenSpecTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

invariant [never] ¬ flag true

section
#gen_spec

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝

-- kukw: tests TRACE_001.no_lost_declaration
/-- error: Veil forgets the `#gen_spec` of the model ForgottenSpecTest when the scope in which it is written ends, and takes further declarations then: write `#gen_spec` directly in the model, not in a `section` opened inside it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set
end

action set_flag (b : Bool) {
  flag b := true
}

end ForgottenSpecTest

-- A `#gen_spec` for which Veil reports an error does not make the definitions of the
-- model again, which then speak of the model without `set_flag`.
veil module FailedSpecTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

invariant [never] ¬ flag true

section
#gen_spec
end

action set_flag (b : Bool) {
  flag b := true
}

#guard_msgs (drop all) in
#gen_spec

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model FailedSpecTest may say something else than its source seems to say, because there is an error for its command `#gen_spec`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end FailedSpecTest

-- Veil does not go on with a model that is opened again. The first property makes the
-- state here, and the old one stays, with `low` and `high` the other way round.
veil module OpenedAgainTest

immutable individual low : Bool
immutable individual high : Bool
individual flag : Bool

#gen_state

end OpenedAgainTest

veil module OpenedAgainTest

immutable individual high : Bool
immutable individual low : Bool
individual flag : Bool

#guard_msgs (drop all) in
invariant [never] low = low

after_init {
  flag := false
}

action rest {
  flag := flag
}

#gen_spec

temporal (only := verify) [low_is_low] □ ⌜ low = low ⌝

-- kukw: tests TRACE_001.one_module
/-- error: there is a Veil model OpenedAgainTest already, and Veil does not go on with it here, but mixes the two: write the whole model in one `veil module`, or give this one another name -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ low = low ⌝ with low_is_low

end OpenedAgainTest

-- Veil takes the property, although it cannot make the state for it: the source has a
-- `Theory` of its own, with the components in another order.
veil module OwnTheoryTest

immutable individual low : Bool
immutable individual high : Bool
individual flag : Bool

structure Theory where
  high : Bool
  low : Bool

#guard_msgs (drop all) in
invariant [never] low = low

after_init {
  flag := false
}

action rest {
  flag := flag
}

#gen_spec

temporal (only := verify) [low_is_low] □ ⌜ low = low ⌝

-- kukw: tests TRACE_001.no_error
/-- error: the Veil model OwnTheoryTest may say something else than its source seems to say, because there is an error for its command `invariant [never] low = low`: correct it or remove it -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ low = low ⌝ with low_is_low

end OwnTheoryTest

-- Veil writes `ghost relation halted (n : node)` for a `program`, and the component `n`
-- of the state takes the place of this parameter. No command of the source shows it.
veil module ProgramTest

type node
immutable individual n : node

network (synchrony := async)
message ping (x : node)
var got : Bool := false

program (self : node) {
  if self = n then
    recv (ping y)
    got := true
  else
    got := true
}

action rest {
  got N := got N
}

invariant [waits] pc n ≠ pc_done
invariant [silent] ∀ s d x : node, ping_net s d x = false

#gen_spec

#gen_theorems

temporal (only := verify) [nobody_halts] □ ⌜ ∀ a : node, ¬ halted a ⌝
prove_temporal_by [nobody_halts]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.rest, ?_⟩
  simp only [NextTr, rest.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.no_program
/-- error: the Veil model ProgramTest has a `network`, and Veil writes declarations for its `program` that the source does not have, so that the model may say something else than it seems to: put `#desugar_program` after the `program`, and replace its `network`, `message`, `var` and `program` by the plain commands that Veil prints -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ∀ a : node, ¬ halted a ⌝ with nobody_halts

-- Below `proved`, such a model is linked.
-- kukw: tests TRACE_001.accepts_link
formalizes LINK_001.one_leader with silent

end ProgramTest

-- Veil can also reject the `program`, and leave its actions out.
veil module RejectedProgramTest

type node

network (synchrony := async)
message ping (x : node)
var got : Bool := false

#guard_msgs (drop all) in
program (self : node) {
  broadcast (ping self)
  recv (ping y)
  got := nothing
}

action rest {
  got N := got N
}

invariant [never] ∀ a : node, got a = false

#gen_spec

temporal (only := verify) [never_got] □ ⌜ ∀ a : node, got a = false ⌝

-- kukw: tests TRACE_001.no_program
/-- error: the Veil model RejectedProgramTest has a `network`, and Veil writes declarations for its `program` that the source does not have, so that the model may say something else than it seems to: put `#desugar_program` after the `program`, and replace its `network`, `message`, `var` and `program` by the plain commands that Veil prints -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ∀ a : node, got a = false ⌝ with never_got

end RejectedProgramTest

-- The actions of a model whose name is below that of another one are not lost ones of it.
veil module NamedModelTest.Small

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

invariant [never] ¬ flag true

#gen_spec

end NamedModelTest.Small

veil module NamedModelTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

action rest {
  flag B := flag B
}

invariant [never] ¬ flag true

-- An error of a link changes no model.
#guard_msgs (drop error) in
formalizes LINK_001.no_such_criterion with never

#gen_spec

#gen_theorems

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝
prove_temporal_by [never_set]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.rest, ?_⟩
  simp only [NextTr, rest.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.accepts_link
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end NamedModelTest

-- Dropping the error of a name that Lean reads as something else does not help: the
-- link is an error too. Here, the variable `Option` makes `set_flag` write elsewhere.
veil module DroppedErrorTest

relation flag (b : Bool)

#gen_state

after_init {
  flag B := false
}

#guard_msgs (drop error) in
action set_flag (b : Bool) {
  let Option : ZzStand := default
  flag b := true
}

invariant [wrong] ¬ flag true

#gen_spec

#gen_theorems

temporal (only := verify) [never_set] □ ⌜ ¬ flag true ⌝
prove_temporal_by [never_set]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.set_flag default, ?_⟩
  simp only [NextTr, set_flag.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.names_not_hidden
/-- error: in the Veil model DroppedErrorTest, the name 'Option' may mean something else than it seems to, as an error of a command of the model says: use another name there -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ¬ flag true ⌝ with never_set

end DroppedErrorTest

-- Many names of a model may be those of Lean's or Veil's constants, since only what
-- Veil itself writes is looked at: `State`, `Mode`, `Inv`, `Max` and `cond`, and
-- the variables `id` and `hash`, which Veil passes on as arguments.
/-- The modes of the project. -/
public inductive OwnNames.Mode where
  | on
  | off
  deriving DecidableEq, Inhabited

/-- A structure of the project. -/
public structure State where
  /-- A field. -/
  value : Nat

veil module OwnStateTest

enum Mode = { on, off }
individual own_mode : Mode
individual mode : OwnNames.Mode
individual flag : Bool

#gen_state

after_init {
  own_mode := on
  mode := OwnNames.Mode.on
  flag := false
}

ghost relation exception := flag
ghost relation Max (b : Bool) := b = flag

transition stay {
  flag' = flag ∧ mode' = mode ∧ own_mode' = own_mode
}

action pass (id hash : Bool) {
  flag := id && hash
}

action toggle {
  let set_flag := !flag
  let cond := set_flag
  flag := cond
}

action set_flag {
  flag := true
}

invariant [boolean] flag = true ∨ flag = false
invariant [Inv] ∀ id : Bool, Max id ∨ ¬ Max id

#gen_spec

#gen_theorems

temporal (only := verify) [flag_always] □ ⌜ flag = true ∨ flag = false ⌝
prove_temporal_by [flag_always]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.set_flag, ?_⟩
  simp only [NextTr, set_flag.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.accepts_link, TRACE_001.names_not_hidden, TRACE_001.variable_names, TRACE_001.parameter_names
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

end OwnStateTest
