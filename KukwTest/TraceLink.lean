module

public import Veil
public import Kukw.TraceLink
public import KukwTest.Requirement
public import KukwTest.TraceLink.Imported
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
formalizes TEST_001.it_is_done with single_leader

end LinkTest

-- A property linked outside its model is not linked inside the model.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes LINK_001.one_leader with LinkTest.single_leader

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

-- A definition of an imported module is linked like one of the same module, also
-- when its value is not exported, so that it is seen as an axiom.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links
formalizes LINK_002.greater with importedOne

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
  let imported : TraceLink ← find `TEST_001.it_is_done `LinkTest.single_leader
  unless imported.requirementId == `TEST_001 do
    Lean.throwError m!"the link to an imported criterion is not recorded: {repr imported}"
  let theorem_ : TraceLink ← find `LINK_002.greater `lt_succ'
  unless theorem_.hasProposition && theorem_.modelProof.isNone do
    Lean.throwError m!"the link to a theorem is not recorded with its proposition: {repr theorem_}"
  let imported : TraceLink ← find `LINK_002.greater `importedLtSucc
  unless imported.hasProposition do
    Lean.throwError m!"the link to an imported theorem is not recorded with its proposition: {repr imported}"
  let definition : TraceLink ← find `LINK_002.greater `importedOne
  unless !definition.hasProposition && definition.modelProof.isNone do
    Lean.throwError m!"the link to an imported definition records a proposition or a proof: {repr definition}"

-- A link records whether its declaration is a declaration of the Veil model in
-- which it is linked: a property, an action or a ghost relation linked inside
-- the model, and not a theorem or a property linked outside its model.
-- kukw: tests TRACE_003.outside_model, TRACE_003.no_property
run_cmd do
  let links := traceLinks (← Lean.getEnv)
  let inModel (criterion decl : Lean.Name) : List Bool :=
    (links.filter fun l => l.criterion == criterion && l.decl == decl).toList.map (·.inModel)
  unless inModel `LINK_001.one_leader `LinkTest.single_leader == [true, false] do
    Lean.throwError m!"a property is not recorded as linked inside its model, and then outside it: {inModel `LINK_001.one_leader `LinkTest.single_leader}"
  unless inModel `LINK_001.elect_without_leader `LinkTest.elect == [true] &&
      inModel `LINK_001.elect_without_leader `LinkTest.has_leader == [true] do
    Lean.throwError "an action or a ghost relation is not recorded as a declaration of its model"
  unless inModel `LINK_002.greater `lt_succ' == [false, false] do
    Lean.throwError "a theorem is recorded as a declaration of a model"
  let outside := links.filter fun l => l.criterion == `LINK_001.one_leader && !l.inModel
  unless outside.map (·.outsideModel) == #[some `LinkTest] do
    Lean.throwError m!"the model of a property linked outside it is not recorded: {repr outside}"

-- A link records what it formalizes as the spec writes it: the proposition after
-- `as` of a theorem, the expression of a property of a Veil model linked inside
-- its model, or the declaration of an action of the model, and nothing for a
-- ghost relation, whose text Veil does not keep, or for a property linked
-- outside its model.
-- kukw: tests VIEW_001.formal_definitions
run_cmd do
  let links := traceLinks (← Lean.getEnv)
  let text (criterion decl : Lean.Name) : List (Option String) :=
    (links.filter fun l => l.criterion == criterion && l.decl == decl).toList.map (·.text)
  unless text `LINK_001.one_leader `LinkTest.single_leader == [some "leader N ∧ leader M → N = M", none] do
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
-- kukw: tests REQ_002.no_link_to_withdrawn, TRACE_001.unresolved; checks RequirementIds.link_declared
/-- error: requirement 'TEST_005' is withdrawn: a spec does not link to it -/
#guard_msgs in
formalizes TEST_005 with LinkTest.single_leader

-- kukw: tests REQ_002.no_link_to_withdrawn, TRACE_001.unresolved; checks RequirementIds.link_declared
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
/-- error: 'LinkTest.single_leader' is not a theorem: `as` states the proposition that a theorem proves -/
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
