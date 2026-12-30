module

public import Veil
public import Kukw.TraceLink
public import KukwTest.Requirement
public import KukwTest.TraceLink.Imported
public import Kukw.MissingLinks
meta import Kukw.MissingLinks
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
/-- error: 'LinkTest.elect' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and the declaration that represents a term of the glossary to the term, `formalizes <term> with <declaration>` -/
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
-- definitions, such as `>` for `<`, and the functions that Lean makes for `match`
-- are unfolded; implicit binders, the names of bound variables and the notation
-- of numbers do not matter.
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ n : Nat, n < Nat.succ n with lt_succ'
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ k : Nat, k + 1 > k with lt_succ'

-- A theorem of an imported module is linked in the same way.
-- kukw: tests TRACE_001.accepts_link, TRACE_001.links, TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ n : Nat, n < n + 1 with importedLtSucc

namespace MatchTest

/-- The mode of a fictional machine. -/
public inductive Mode where | idle | busy | off

/-- The state of a fictional door, with instances whose functions have a `match` too. -/
public inductive Door where | opened | closed
deriving Repr, Hashable

public theorem wildcard (m : Mode) : match m with | .idle => True | _ => 0 = 0 := by cases m <;> trivial
public theorem ifLet (m : Mode) : if let .idle := m then True else 0 = 0 := by cases m <;> trivial
public theorem isIdle (m : Mode) : m matches .idle ∨ True := .inr trivial
public theorem derived (d : Door) : match d with | .opened => True | .closed => 0 = 0 := by cases d <;> trivial

-- Lean makes a function of its own for a `match`, and may give the proposition
-- another one than the theorem. They are the same when they are written the same.
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ m : Mode, match m with | .idle => True | _ => 0 = 0 with wildcard
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ m : Mode, if let .idle := m then True else 0 = 0 with ifLet
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ m : Mode, m matches .idle ∨ True with isIdle
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ d : Door, match d with | .opened => True | .closed => 0 = 0 with derived
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater
  as ∀ l : ImportedLamp, match l with | .on => True | .off => 0 = 0 | .blinking => 1 = 1 with importedMatch
-- kukw: tests TRACE_001.proposition_checked
formalizes LINK_002.greater as ∀ l : ImportedLamp, match l with | .on => True | _ => 0 = 0 with importedWildcard

/-- A definition that the alternative of a `match` does not unfold. -/
@[expose] public def Same (n : Nat) : Prop := n = n
public theorem same (m : Mode) (n : Nat) : match m with | .idle => Same n | _ => True := by
  cases m <;> simp [Same]

-- A `match` with another pattern, with another proposition in an alternative, or
-- with one that holds only once a definition is unfolded, is not the same.
-- kukw: tests TRACE_001.proposition_checked
/--
error: theorem 'MatchTest.same' does not prove the proposition: it proves
  ∀ (m : Mode) (n : Nat),
    match m with
    | Mode.idle => Same n
    | x => True
-/
#guard_msgs in
formalizes LINK_002.greater as ∀ (m : Mode) (n : Nat), match m with | .busy => Same n | _ => True with same
-- kukw: tests TRACE_001.proposition_checked
/--
error: theorem 'MatchTest.same' does not prove the proposition: it proves
  ∀ (m : Mode) (n : Nat),
    match m with
    | Mode.idle => Same n
    | x => True
-/
#guard_msgs in
formalizes LINK_002.greater as ∀ (m : Mode) (n : Nat), match m with | .idle => Same (n + 1) | _ => True with same
-- kukw: tests TRACE_001.proposition_checked
/--
error: theorem 'MatchTest.same' does not prove the proposition: it proves
  ∀ (m : Mode) (n : Nat),
    match m with
    | Mode.idle => Same n
    | x => True
-/
#guard_msgs in
formalizes LINK_002.greater as ∀ (m : Mode) (n : Nat), match m with | .idle => n = n | _ => True with same

end MatchTest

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
  let .property conditions := link.linked | Lean.throwError m!"the link to a property is not recorded as one: {repr link}"
  let proof := conditions.qsort Lean.Name.lt
  let expected := #[`LinkTest.elect_doesNotThrow, `LinkTest.elect_single_leader,
    `LinkTest.initializer_doesNotThrow, `LinkTest.initializer_single_leader].qsort Lean.Name.lt
  unless link.requirementId == `LINK_001 && proof == expected do
    Lean.throwError m!"the link to a property does not record its proof: {repr link}"
  let early : TraceLink ← find `LINK_001.elect_without_leader `LinkTest.single_leader
  unless early.linked == .property #[] do
    Lean.throwError m!"a link before `#gen_spec` records a proof: {repr early}"
  let actionLink : TraceLink ← find `LINK_001.elect_without_leader `LinkTest.elect
  unless actionLink.linked == .modelDeclaration && actionLink.names.isEmpty do
    Lean.throwError m!"a link to an action records a proof: {repr actionLink}"
  let imported : TraceLink ← find `TEST_001.it_is_done `LinkTest.elect
  unless imported.requirementId == `TEST_001 do
    Lean.throwError m!"the link to an imported criterion is not recorded: {repr imported}"
  let theorem_ : TraceLink ← find `LINK_002.greater `lt_succ'
  unless theorem_.linked == .theorem do
    Lean.throwError m!"the link to a theorem is not recorded with its proposition: {repr theorem_}"
  let imported : TraceLink ← find `LINK_002.greater `importedLtSucc
  unless imported.linked == .theorem do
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
/-- error: 'double' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and the declaration that represents a term of the glossary to the term, `formalizes <term> with <declaration>` -/
#guard_msgs in
formalizes TEST_001.it_is_done with double
-- kukw: tests TRACE_001.rejects_definition
/-- error: 'importedOne' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and the declaration that represents a term of the glossary to the term, `formalizes <term> with <declaration>` -/
#guard_msgs in
formalizes LINK_002.greater with importedOne

/-! ## Links to terms

The terms `test_flag` and `test_set` are declared in `KukwTest.Requirement`. -/

/-- A type that represents a term. -/
public inductive Switch where
  /-- One value. -/
  | on
  /-- The other value. -/
  | off

/-- A structure with a parameter, which is a type for each type. -/
structure Box (α : Type) where
  /-- What is in it. -/
  content : α

/-- A proposition. -/
inductive Holds : Prop where
  | intro

/-- A type whose values are some of those of another one. -/
abbrev Small := { n : Nat // n < 3 }

/-- A type of propositions, which is a type itself. -/
abbrev Claim := Prop

/-- A structure with a proof. -/
structure Bounded where
  /-- A number. -/
  number :
    Nat := 0
  /-- The constraint. -/
  bounded : number < 3

set_option linter.defProp false in
/-- A definition whose type is a proposition. -/
def holds : Holds := .intro

/--
Fails unless the link to a term `cmd` is recorded with the declaration `decl` and the
text `text`. The link is removed again, so that the term can have another one.
-/
elab "expect_term_link " cmd:command " records " decl:ident text:str : command => do
  let env ← Lean.getEnv
  Lean.Elab.Command.elabCommand cmd
  let recorded := (termLinks (← Lean.getEnv)).back?.map fun l => (Lean.privateToUserName l.decl, l.text)
  let count := (termLinks (← Lean.getEnv)).size
  Lean.setEnv env
  unless count == (termLinks env).size + 1 && recorded == some (decl.getId, some text.getString) do
    Lean.throwError m!"recorded {repr recorded}"

-- A type, with or without parameters, a predicate, a function, a field and a constructor
-- represent a term. The declaration is recorded as the source writes it.
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links, VIEW_001.formal_definitions
expect_term_link formalizes test_flag with Box records Box "structure Box (α : Type) where
  /-- What is in it. -/
  content : α"
expect_term_link formalizes test_flag with Small records Small "abbrev Small := { n : Nat // n < 3 }"
expect_term_link formalizes test_flag with Claim records Claim "abbrev Claim := Prop"
expect_term_link formalizes test_flag with Holds records Holds "inductive Holds : Prop where
  | intro"
expect_term_link formalizes test_flag with Switch.on records Switch.on "| on"
expect_term_link formalizes test_flag with Box.content records Box.content "content : α"
expect_term_link formalizes test_flag with Bounded.number records Bounded.number "number :
  Nat := 0"

-- What states a claim represents no term: a theorem, and another declaration whose type
-- is a proposition, such as a field that holds a proof. Those of a Veil model are below.
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'holds' is a declaration whose type is a proposition, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_flag with holds
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'Bounded.bounded' is a theorem, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_flag with Bounded.bounded

-- A link names one declaration.
-- kukw: tests TRACE_006.rejects_other_link
/-- error: a link to a term names one declaration, which represents what the term names: when 'test_flag' stands for several things, define one declaration for them, or a term for each -/
#guard_msgs in
formalizes test_flag with Switch, Small

-- kukw: tests TRACE_006.accepts_link, TRACE_006.links
formalizes test_flag with Switch

-- A term has one declaration: a second link is an error, also to the same one.
-- kukw: tests TRACE_006.rejects_second_link
/-- error: the term 'test_flag' is already linked to 'Switch': one declaration represents a term in all specs -/
#guard_msgs in
formalizes test_flag with Small
-- kukw: tests TRACE_006.rejects_second_link
/-- error: the term 'test_flag' is already linked to 'Switch': one declaration represents a term in all specs -/
#guard_msgs in
formalizes test_flag with Switch
-- A declaration represents one term.
-- kukw: tests TRACE_006.rejects_shared
/-- error: 'Switch' is already linked to the term 'test_flag': a declaration represents one term, because code that follows it names only the declaration. When both words mean the same, use one term, and otherwise declare what represents 'test_set' on its own -/
#guard_msgs in
formalizes test_set with Switch

/-- A notation that binds a variable `x` of its own. -/
macro "for_each " p:term:max : term => `(∀ x, $p x)

veil module ScopeTest

individual x : Bool

#gen_state

-- A variable that a macro binds is another one than what the text calls by the same name,
-- such as the `x` of `fun | …`.
-- kukw: tests TRACE_007.declaration_use, TRACE_007.written_words
run_cmd do
  let some mod ← currentModel? | Lean.throwError "no model"
  for (text, expected) in [("(fun | true => x | false => True) b", #[`ScopeTest.x]), ("for_each (fun i => x)", #[`ScopeTest.x]),
      ("for_each (fun x => x)", #[])] do
    let .ok written := Lean.Parser.runParserCategory (← Lean.getEnv) `term text | Lean.throwError "{text} does not parse"
    let expanded ← expandNotations written
    unless (← writtenParts mod expanded) == expected && (← writtenInModel mod #[`ScopeTest.x] expanded) == expected do
      Lean.throwError "{text} is seen to write {← writtenParts mod expanded}"

end ScopeTest

veil module TermTest

individual flag : Bool
-- A comment before a component, which is not part of it.
immutable relation near :
  Bool → Bool → Bool

#gen_state

assumption [near_refl] ∀ (x : Bool), near x x

ghost relation is_set := flag = true

  -- A comment before the type, which is not part of it.
  ghost function SetFlag : Type :=
    { b : Bool // b = true ∧ is_set }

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
/-- error: 'TermTest.flag_bool' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_set' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_set with flag_bool

#guard_msgs (drop warning) in
#gen_spec

-- An action, a ghost relation, and a component of the state or the theory represent a term.
-- A component has the name that a user writes, and not that of the field that Veil makes.
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links, TRACE_005.component_name, VIEW_001.formal_definitions
expect_term_link formalizes test_set with set_flag records TermTest.set_flag "action set_flag {
  flag := true
}"
expect_term_link formalizes test_set with is_set records TermTest.is_set "ghost relation is_set := flag = true"
expect_term_link formalizes test_set with flag records TermTest.flag "individual flag : Bool"
expect_term_link formalizes test_set with near records TermTest.near "immutable relation near :
  Bool → Bool → Bool"
expect_term_link formalizes test_set with TermTest.near records TermTest.near "immutable relation near :
  Bool → Bool → Bool"
expect_term_link formalizes test_set with State.flag records TermTest.flag "individual flag : Bool"

-- kukw: tests TRACE_006.rejects_claim
/-- error: 'TermTest.near_refl' is an assumption of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_set' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_set with near_refl

-- The actions and the components that a text writes are found by their names, but not where
-- Lean looks a name up elsewhere: a constructor, a field, or the name of an argument.
-- Neither is a variable that the text binds, but outside its scope the name is one.
-- kukw: tests TRACE_007.declaration_use
run_cmd do
  let some mod ← currentModel? | Lean.throwError "no model"
  for (written, expected) in [(← `(near flag true ∧ TermTest.flag), #[`TermTest.near, `TermTest.flag]),
      (← `(is_set ∧ ∀ k : Kind, k = .flag), #[]), (← `(x.flag ∧ (f x).flag ∧ Kind.set_flag), #[]),
      (← `(x |>.flag near), #[`TermTest.near]), (← `(g (flag := near)), #[`TermTest.near]),
      (← `(({ flag := near } : Kind)), #[`TermTest.near]), (← `(set_flag), #[`TermTest.set_flag]),
      (← `(∀ set_flag, set_flag = flag), #[`TermTest.flag]), (← `(∃ set_flag : Nat, set_flag = 0), #[]),
      (← `(∀ (n set_flag : Nat), set_flag = n), #[]), (← `((fun (set_flag : Nat) n => set_flag = n) = fun set_flag => set_flag.succ), #[]),
      (← `((∀ set_flag, set_flag = 0) ∧ set_flag), #[`TermTest.set_flag]),
      (← `([tlfml| □ (∀ set_flag, ⌜ set_flag ⌝)]), #[]), (← `([tlfml| ∃ set_flag : Nat, ⌜ set_flag = 0 ⌝]), #[]),
      (← `([tlfml| □ (∀ n, (⟨ set_flag n ⟩ → ⌜ flag ⌝))]), #[`TermTest.set_flag, `TermTest.flag]),
      -- `let`, `have` and patterns bind variables too, and what is declared is not seen in its own value.
      (← `(let set_flag := near; set_flag), #[`TermTest.near]), (← `(have set_flag := set_flag; flag), #[`TermTest.set_flag, `TermTest.flag]),
      (← `(let (set_flag, y) := z; set_flag), #[]), (← `(let f (set_flag : Nat) := set_flag; f), #[]),
      (← `(match p with | (set_flag, .near) => set_flag | _ => flag), #[`TermTest.flag]),
      (← `(match p with | .set_flag => set_flag | true => flag), #[`TermTest.set_flag, `TermTest.flag])] do
    let written ← expandNotations written
    let found ← writtenParts mod written
    unless found == expected do Lean.throwError m!"{written} is seen to write {found}"

-- A `ghost function` gives a type that may speak of the state of the model.
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links
formalizes test_set with SetFlag

-- kukw: tests TRACE_006.rejects_claim
/-- error: 'TermTest.flag_kept' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_set' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_set with flag_kept

end TermTest

in_glossary_module glossary_term test_later where
  definition := "what no link stays for"

veil module EnumTest

enum zone = { ambient, chilled }
relation stored : zone → Bool

#gen_state

theory ghost function Zone : Type := zone
theory ghost relation is_chilled (x : zone) := x = chilled

after_init {
  stored Z := false
}

action store (x : zone) {
  stored x := true
}

-- A value of an `enum` has only a name that Veil makes, so it is linked under a name of
-- its own, as the `enum` itself is.
-- kukw: tests TRACE_006.rejects_enum_value
/-- error: 'chilled' is a value of the `enum` 'EnumTest.zone' of a Veil model, for which Veil makes a name that no spec writes: give it a name in the model, such as with `theory ghost relation is_chilled (x : zone) := x = chilled`, and link that to the term 'test_later' -/
#guard_msgs in
formalizes test_later with chilled
-- kukw: tests TRACE_006.rejects_enum_value
/-- error: 'chilled' is a value of the `enum` 'EnumTest.zone' of a Veil model, for which Veil makes a name that no spec writes: give it a name in the model, such as with `theory ghost relation is_chilled (x : zone) := x = chilled`, and link that to the term 'test_later' -/
#guard_msgs in
formalizes test_later with zone_IndT.chilled
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links
expect_term_link formalizes test_later with is_chilled records EnumTest.is_chilled "theory ghost relation is_chilled (x : zone) := x = chilled"
expect_term_link formalizes test_later with Zone records EnumTest.Zone "theory ghost function Zone : Type := zone"

end EnumTest

-- After the end of its model, a declaration is linked and recorded in the same way.
-- kukw: tests TRACE_006.accepts_link, TRACE_006.links, TRACE_005.component_name, VIEW_001.formal_definitions
expect_term_link formalizes test_later with TermTest.set_flag records TermTest.set_flag "action set_flag {
  flag := true
}"
expect_term_link formalizes test_later with TermTest.is_set records TermTest.is_set "ghost relation is_set := flag = true"
expect_term_link formalizes test_later with TermTest.near records TermTest.near "immutable relation near :
  Bool → Bool → Bool"

-- Outside its model, an assumption is recognized too.
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'TermTest.near_refl' is an assumption of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_flag with TermTest.near_refl
#guard Kukw.veilAssumptionsName == Veil.assembledAssumptionsName && `State == Veil.stateName && `Theory == Veil.theoryName

-- The links to terms are recorded apart from those to criteria, with the full
-- names of the declarations, and with these as the source writes them,
-- without their doc comments and the indentation of the first line.
-- kukw: tests TRACE_006.links, VIEW_001.formal_definitions
run_cmd do
  let env ← Lean.getEnv
  let recorded (term : Lean.Name) := ((termLinks env).filter (·.term == term)).map fun l => (l.decl, l.text)
  unless recorded `test_flag == #[(`Switch,
      some "public inductive Switch where\n  /-- One value. -/\n  | on\n  /-- The other value. -/\n  | off")] do
    Lean.throwError m!"the link to a term is not recorded: {recorded `test_flag}"
  unless recorded `test_set == #[(`TermTest.SetFlag,
      some "ghost function SetFlag : Type :=\n  { b : Bool // b = true ∧ is_set }")] do
    Lean.throwError m!"the link to a term is not recorded: {recorded `test_set}"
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
in_glossary_module formalizes test_flg with Switch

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
/-- error: 'lt_succ'' is a theorem, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_flag with lt_succ'
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'importedLtSucc' is a theorem, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_flag with importedLtSucc
-- kukw: tests TRACE_006.rejects_claim
/-- error: 'LinkTest.single_leader' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
#guard_msgs in
formalizes test_flag with LinkTest.single_leader

-- A declaration is linked in the module that declares it: a type of Lean or of the
-- implementation gets a name in the spec. A declaration of another spec is linked in
-- `scripts/test-check-links.py`.
-- kukw: tests TRACE_006.rejects_outside
/-- error: 'Bool' is declared in Init.Prelude: a declaration is linked in the module that declares it, so link it there, or declare what represents 'test_flag' here, such as with `abbrev`, and link that -/
#guard_msgs in
formalizes test_flag with Bool
-- kukw: tests TRACE_006.rejects_outside
/-- error: 'Kukw.VerificationLevel' is declared in Kukw.Requirement.Basic: a declaration is linked in the module that declares it, so link it there, or declare what represents 'test_flag' here, such as with `abbrev`, and link that -/
#guard_msgs in
formalizes test_flag with Kukw.VerificationLevel

/-- A type whose name needs `«»`. -/
abbrev «最終ログイン» := Nat
/-- A type whose namespace needs `«»`. -/
abbrev «two words».last := Nat
-- kukw: tests TRACE_006.rejects_name
/-- error: '«最終ログイン»' has a name that needs `«»`, which a `kukw:` comment cannot name, so that no implementation could follow it: give it a name of identifiers without `«»` -/
#guard_msgs in
formalizes test_flag with «最終ログイン»
-- kukw: tests TRACE_006.rejects_name
/-- error: '«two words».last' has a name that needs `«»`, which a `kukw:` comment cannot name, so that no implementation could follow it: give it a name of identifiers without `«»` -/
#guard_msgs in
formalizes test_flag with «two words».last
-- A private declaration is named without its module, and other names need no `«»`.
-- kukw: tests TRACE_006.rejects_name
#guard Kukw.isPlainName `Spec.v2.foo' && Kukw.isPlainName `α₁ && !Kukw.isPlainName `Spec.«a b» && !Kukw.isPlainName `Spec.«a.b»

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
/-- error: 'FormulaTest.flag_always' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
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
/-- error: 'FormulaTest.flag_always' is a property or a trusted invariant of a Veil model, which states a claim: link it to an acceptance criterion, and to the term 'test_flag' the declaration that represents it, such as a type, a predicate or an action -/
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
  unless links.all fun l => l.criterion == `LINK_002.greater &&
      match l.linked with
      | .temporal theorems conditions =>
        theorems == #[`FormulaTest.flag_always._proof, `FormulaTest.progress._proof] && conditions.size == 4
      | _ => false do
    Lean.throwError m!"unexpected proofs: {repr links}"
  if env.contains (`FormulaTest ++ formulaName) then
    Lean.throwError "the definition of the formula after `as` is left behind"

/-! ## What a claim names -/

/-- A structure, one of whose fields has a type that no other declaration names. -/
public structure Named where
  number : Nat
  flag : Option Nat

/-- A predicate whose definition names what its own type does not. -/
@[expose] public def isSmall (n : Nat) : Prop := (⟨n, none⟩ : Named).number < 10

public theorem named_number (x : Named) : x.number = x.number := rfl
public theorem small_zero : isSmall 0 := by simp [isSmall]
public theorem named_flag (n : Nat) : (Named.mk n none).flag = none := rfl
public theorem named_braces (n : Nat) : ({ number := n, flag := none } : Named) = ⟨n, none⟩ := rfl

-- kukw: tests TRACE_007.declaration_use
formalizes LINK_002.greater as ∀ x : Named, x.number = x.number with named_number
formalizes LINK_002.greater as isSmall 0 with small_zero
formalizes LINK_002.greater as ∀ n : Nat, (Named.mk n none).flag = none with named_flag
formalizes LINK_002.greater as ∀ n : Nat, ({ number := n, flag := none } : Named) = ⟨n, none⟩ with named_braces

-- A proposition uses a type that it names, or that occurs in the type of what it
-- names, such as of a field, but not one that only a definition or another field of a
-- structure names. It uses a field that it writes in braces, which Lean does not keep.
-- kukw: tests TRACE_007.declaration_use; checks MissingLinks.uses_iff
run_cmd do
  let env ← Lean.getEnv
  let signature := MissingLinks.signatures env
  let used (decl name : Lean.Name) : Lean.Elab.Command.CommandElabM Bool := do
    let some link := (traceLinks env).find? (·.decl == decl) | Lean.throwError m!"no link of {decl}"
    return MissingLinks.uses signature link name
  for (decl, name, expected) in [(`named_number, `Named, true), (`named_number, `Option, false),
      (`named_flag, `Option, true), (`small_zero, `Named, false), (`small_zero, `Nat, true),
      (`named_braces, `Named.number, true), (`named_braces, `Named.flag, true), (`named_number, `Named.number, true),
      (`named_number, `Named.flag, false), (`named_flag, `Named.number, false)] do
    unless (← used decl name) == expected do
      Lean.throwError m!"{decl} is seen to {if expected then "not " else ""}use {name}"

/-! ## What a claim writes -/

namespace WrittenTest

/-- A structure, whose fields are written in several ways. -/
public structure Item where
  number : Nat
  label : String

/-- A type with a constructor that is written without its name. -/
public inductive Place where
  | shelf (item : Item)
  | gone

/-- A structure with a field of the same name as one of `Item`. -/
public structure Crate where
  number : Nat

/-- A type with a constructor of the same name as one of `Place`. -/
public inductive Lamp where
  | lit
  | gone

/-- A relation that a notation stands for. -/
@[expose] public def precedes (a b : Item) : Prop := a.number < b.number
infix:50 " ≺ " => precedes

/-- A relation that an instance puts behind a symbol of Lean. -/
@[expose] public def smaller (a b : Item) : Prop := a.number < b.number
public instance : LT Item := ⟨smaller⟩

/-- A function that a coercion adds. -/
@[expose] public def itemNumber (i : Item) : Nat := i.number
public instance : Coe Item Nat := ⟨itemNumber⟩

/-- A predicate that is applied with a dot. -/
@[expose] public def Item.first (i : Item) : Prop := i.number = 0

/-- A constraint that only `SmallItem` has. -/
@[expose] public def small (i : Item) : Prop := i.number < 3

/-- A type with a constraint. -/
public abbrev SmallItem := { i : Item // small i }

end WrittenTest

open WrittenTest in
-- What a proposition writes is found from what Lean records for its text: an identifier,
-- also after a dot, a field, a constructor or a structure in braces or angle brackets,
-- and a notation, in the order of the text, each once. What Lean adds is left out: the
-- constraint of a type, a coercion, an instance, and the type of a variable or of `_`.
-- kukw: tests TRACE_007.written_words
run_cmd do
  let written (stx : Lean.Term) : Lean.Elab.Command.CommandElabM (Array Lean.Name) := do
    let (_, written) ← Lean.Elab.Command.liftTermElabM <| withWritten do
      let proposition ← Lean.Elab.Term.elabType stx
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.instantiateMVars proposition
    return written.filter (`WrittenTest).isPrefixOf
  let parse (text : String) : Lean.Elab.Command.CommandElabM Lean.Term := do
    match Lean.Parser.runParserCategory (← Lean.getEnv) `term text with
    | .ok stx => return ⟨stx⟩
    | .error e => Lean.throwError m!"{e}"
  for (text, expected) in [
      ("∀ i : Item, i.first ∧ i.number = 1 ∧ Item.first i", #[`WrittenTest.Item, `WrittenTest.Item.first, `WrittenTest.Item.number]),
      ("∀ (p : Place) (i : Item), p = .shelf i ∨ .gone = p", #[`WrittenTest.Place, `WrittenTest.Item, `WrittenTest.Place.shelf, `WrittenTest.Place.gone]),
      ("∀ p : Place, match p with | .shelf _ => True | _ => False", #[`WrittenTest.Place, `WrittenTest.Place.shelf]),
      ("∃ i j : Item, i ≺ j", #[`WrittenTest.Item, `WrittenTest.precedes]),
      ("∃ i j : Item, i < j", #[`WrittenTest.Item]),
      ("∃ i : Item, (i : Nat) = 0", #[`WrittenTest.Item]),
      ("∃ i : SmallItem, i.1.number = 0", #[`WrittenTest.SmallItem, `WrittenTest.Item.number]),
      ("∃ small : Nat, ∃ i : SmallItem, i.1 = i.1 ∧ small = 0", #[`WrittenTest.SmallItem]),
      ("∀ p : Place, p = .shelf ⟨0, \"\"⟩", #[`WrittenTest.Place, `WrittenTest.Place.shelf, `WrittenTest.Item.mk]),
      ("∀ p : Place, p = .shelf { number := 0, label := \"\" }",
        #[`WrittenTest.Place, `WrittenTest.Place.shelf, `WrittenTest.Item.mk, `WrittenTest.Item.number, `WrittenTest.Item.label]),
      ("∀ x, x = Item.mk 0 \"\"", #[`WrittenTest.Item.mk])] do
    let found ← written (← parse text)
    unless found == expected do Lean.throwError m!"`{text}` is seen to write {found}, not {expected}"

/-- A type of a component of the state. -/
public abbrev Colour := Nat

-- A model with a guard that uses the type `Lit`, which only one of its formulas names.
veil module NamesTest

type node

relation lit : node → Bool

#gen_state

ghost relation shining (n : node) := lit n
ghost function Lit : Type := { n : node // shining n }

after_init {
  lit N := false
}

action light (n : node) {
  require ∀ l : Lit, l.1 ≠ n
  lit n := true
}

action rest {
  pure ()
}

#guard_msgs (drop warning) in
#gen_spec

#gen_theorems

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.rest, ?_⟩
  simp only [NextTr, rest.ext.tr]
  exact ⟨_, rfl⟩

temporal (only := verify) [always_boolean] □ (∀ n, (⟨ light n ⟩ → ⌜ shining n ∨ ¬ shining n ⌝))
prove_temporal_by [always_boolean]
  tclear hInit hInv hNext
  tmonotone
  unveil_temporal
  grind
temporal (only := verify) [always_lit] □ (∀ n, (⟨ light n ⟩ → ⌜ ∀ l : Lit, shining l.1 ⌝))
prove_temporal_by [always_lit]
  tclear hInit hInv hNext
  tmonotone
  simp only [Lit, Subtype.forall]
  unveil_temporal
  grind

formalizes LINK_001.one_leader with light
formalizes LINK_002.greater as □ (∀ n, (⟨ light n ⟩ → ⌜ shining n ∨ ¬ shining n ⌝)) with always_boolean
formalizes LINK_002.greater as □ (∀ n, (⟨ light n ⟩ → ⌜ ∀ l : Lit, shining l.1 ⌝)) with always_lit

open WrittenTest in
-- In a model, a name is found from the text: a relation behind a notation, a constructor
-- and a field by their last part, but only among what the claim names, and no variable
-- that the text binds.
-- kukw: tests TRACE_007.written_words
run_cmd do
  let some mod ← currentModel? | Lean.throwError "no model"
  let names := #[`NamesTest.lit, `NamesTest.shining, `NamesTest.light, `WrittenTest.precedes, `WrittenTest.Item.number, `WrittenTest.Place.shelf]
  for (written, expected) in [(← `(shining n ∧ lit n ∧ NamesTest.shining m), #[`NamesTest.shining, `NamesTest.lit]),
      (← `(i ≺ j ∧ lit n), #[`WrittenTest.precedes, `NamesTest.lit]), (← `(p = .shelf i ∧ i.number = 0), #[`WrittenTest.Place.shelf, `WrittenTest.Item.number]),
      (← `(small i ∧ rest ∧ i.label = l), #[]),
      (← `(∀ (light : Nat) (lit : WrittenTest.Item), lit.number = light), #[`WrittenTest.Item, `WrittenTest.Item.number]),
      (← `(x = .gone), #[]), (← `(x = { number := 0, label := l }), #[])] do
    let found ← writtenInModel mod names (← expandNotations written)
    unless found == expected do Lean.throwError m!"{written} is seen to write {found}"
  -- In a pattern and in braces, only the parts of what the claim builds or matches are found.
  let names := names ++ #[`WrittenTest.Item.mk, `WrittenTest.Place.gone, `WrittenTest.Crate, `WrittenTest.Lamp]
  for (written, expected) in [
      (← `(match p with | .gone => True | .shelf i => lit i.number), #[`WrittenTest.Place.gone, `WrittenTest.Place.shelf, `NamesTest.lit, `WrittenTest.Item.number]),
      (← `(match p with | WrittenTest.Place.gone => True | _ => False), #[`WrittenTest.Place.gone]),
      (← `(x = { number := 0, label := l }), #[`WrittenTest.Item.number, `WrittenTest.Item.label])] do
    let found ← writtenInModel mod names (← expandNotations written)
    unless found == expected do Lean.throwError m!"{written} is seen to write {found}"

end NamesTest

-- A model whose state has a component with the type `Colour`.
veil module NamesOfProperty

type node

relation lit : node → Bool
relation painted : node → Colour → Bool
individual current : Colour

#gen_state

ghost relation shining (n : node) := lit n
ghost function Lit : Type := { n : node // shining n }

after_init {
  lit N := false
  painted N C := false
  current := 0
}

safety [boolean] shining N ∨ ¬ shining N
safety [any_colour] painted N C ∨ ¬ painted N C
safety [same_colour] current = current
safety [in_braces] ({ number := 0, label := "" } : WrittenTest.Item) = ⟨0, ""⟩ ∧ ∀ c : WrittenTest.Crate, c = c
safety [in_pattern] ∀ p : WrittenTest.Place, (match p with | .gone => True | _ => True) ∧ ∀ l : WrittenTest.Lamp, l = l
#guard_msgs (drop warning) in
safety [lit_shines] ∀ l : Lit, shining l.1

#guard_msgs (drop warning) in
#gen_spec

formalizes LINK_001.one_leader with boolean, any_colour, same_colour, lit_shines, in_braces, in_pattern

end NamesOfProperty

-- A claim of a model names what its text names. What Veil adds is left out: the
-- parameters that the guard of `light` needs, which name `Lit`, the transition of
-- `light`, and the theory and the state, also when a ghost relation is given them. An
-- action and a component of the state are named where the text writes them. Only a claim that uses a component of the
-- state names its type, such as `same_colour`, in which no variable has the type.
-- kukw: tests TRACE_007.declaration_use
run_cmd do
  let env ← Lean.getEnv
  for (decl, expected) in [(`NamesTest.always_boolean, #[`NamesTest.light, `NamesTest.shining]),
      (`NamesTest.always_lit, #[`NamesTest.Lit, `NamesTest.light, `NamesTest.shining]), (`NamesTest.light, #[]),
      (`NamesOfProperty.boolean, #[`NamesOfProperty.shining]), (`NamesOfProperty.any_colour, #[`Colour, `NamesOfProperty.painted]),
      (`NamesOfProperty.same_colour, #[`Colour, `NamesOfProperty.current]),
      (`NamesOfProperty.lit_shines, #[`NamesOfProperty.Lit, `NamesOfProperty.shining])] do
    let some link := (traceLinks env).find? (·.decl == decl) | Lean.throwError m!"no link of {decl}"
    let named := link.names.filter fun n => (`NamesTest).isPrefixOf n || (`NamesOfProperty).isPrefixOf n || n == `Colour
    unless named.qsort Lean.Name.lt == expected do
      Lean.throwError m!"{decl} is seen to name {named}"

-- What a formula or a property writes is found in the order of its text, each once: the
-- actions and the components, and the ghost relations and functions of the model. What
-- Veil adds is left out, also the type of a component, such as `Colour` of `painted`, and
-- an action that is linked itself writes nothing.
-- kukw: tests TRACE_007.written_words
run_cmd do
  let env ← Lean.getEnv
  for (decl, expected) in [(`NamesTest.always_boolean, #[`NamesTest.light, `NamesTest.shining]),
      (`NamesTest.always_lit, #[`NamesTest.light, `NamesTest.Lit, `NamesTest.shining]), (`NamesTest.light, #[]),
      (`NamesOfProperty.boolean, #[`NamesOfProperty.shining]), (`NamesOfProperty.any_colour, #[`NamesOfProperty.painted]),
      (`NamesOfProperty.same_colour, #[`NamesOfProperty.current]),
      (`NamesOfProperty.lit_shines, #[`NamesOfProperty.Lit, `NamesOfProperty.shining])] do
    let some link := (traceLinks env).find? (·.decl == decl) | Lean.throwError m!"no link of {decl}"
    let written := link.written.filter fun n => (`NamesTest).isPrefixOf n || (`NamesOfProperty).isPrefixOf n || n == `Colour
    unless written == expected do
      Lean.throwError m!"{decl} is seen to write {written}"

-- What only the guard of an action contains, here `Lit`, is not used by a claim that
-- names the action, although Veil puts it into the type of the action.
-- kukw: tests TRACE_007.declaration_use
run_cmd do
  let env ← Lean.getEnv
  let some info := (env.setExporting false).find? `NamesTest.light | Lean.throwError "no action"
  unless info.type.getUsedConstants.contains `NamesTest.Lit do Lean.throwError "the type of the action does not name `Lit`"
  let some link := (traceLinks env).find? (·.decl == `NamesTest.always_boolean) | Lean.throwError "no link"
  let uses := MissingLinks.uses (MissingLinks.signatures env) link
  -- A field in braces and a constructor in a pattern are used, but not those of the same
  -- name of another type that the claim names.
  for (decl, name, expected) in [(`NamesOfProperty.in_braces, `WrittenTest.Item.number, true), (`NamesOfProperty.in_braces, `WrittenTest.Crate.number, false),
      (`NamesOfProperty.in_pattern, `WrittenTest.Place.gone, true), (`NamesOfProperty.in_pattern, `WrittenTest.Lamp.gone, false)] do
    let some link := (traceLinks env).find? (·.decl == decl) | Lean.throwError "no link"
    unless link.names.contains (typeOfPart env name) && MissingLinks.uses (MissingLinks.signatures env) link name == expected &&
        link.written.contains name == expected do
      Lean.throwError m!"{decl} is seen to {if expected then "not " else ""}use {name}: {link.names}, {link.written}"
  unless uses `NamesTest.light && uses `NamesTest.shining && !uses `NamesTest.Lit && !uses `NamesTest.lit && !uses `NamesTest.rest do
    Lean.throwError "the claim is seen to use something else"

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

-- A link with a formula reports components whose names clash, also when `#guard_msgs`
-- drops the error at `#gen_spec`.
veil module ClashingNamesTest

individual flag : Bool
individual flag_conc : Bool

#gen_state

after_init {
  flag := false
  flag_conc := false
}

action rest {
  flag := flag
}

invariant [boolean] flag = true ∨ flag = false

#guard_msgs (drop error) in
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
  refine ⟨Label.rest, ?_⟩
  simp only [NextTr, rest.ext.tr]
  exact ⟨_, rfl⟩

-- kukw: tests TRACE_001.component_names
/-- error: in the model ClashingNamesTest, Veil binds 'flag_conc' for the component 'flag' of the state, so that the component or the parameter 'flag_conc' of the model is not always seen: give one of the two another name -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

end ClashingNamesTest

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
/-- error: the Veil model ProgramTest has a `program`, and Veil writes declarations for it that the source does not have, so that the model may say something else than it seems to: put `#desugar_program` after the `program`, and replace its `network`, `message`, `var` and `program` by the plain commands that Veil prints -/
#guard_msgs in
formalizes LINK_002.greater as □ ⌜ ∀ a : node, ¬ halted a ⌝ with nobody_halts

-- Below `proved`, such a model is linked.
-- kukw: tests TRACE_001.accepts_link
formalizes LINK_001.one_leader with silent

end ProgramTest

-- The commands that `#desugar_program` prints are in the source, so a model with them is
-- linked, also with a component `pc` of the type `pc_label`.
veil module DesugaredProgramTest

type node
immutable individual first : node

enum pc_label = {pc_start, pc_done}

function pc : node → pc_label

relation got : node → Bool

#gen_state

ghost relation halted (n : node) :=
  pc n = pc_done

after_init {
  pc N := pc_start
  got NSELF := false
}

action node_start (self : node) {
  require pc self = pc_start
  if self = first then
    got self := true
  pc self := pc_done
  return
}

action rest {
  got N := got N
}

invariant [knows] ∀ a : node, halted a ∨ ¬ halted a

#gen_spec

#gen_theorems

temporal (only := verify) [halted_or_not] □ ⌜ ∀ a : node, halted a ∨ ¬ halted a ⌝
prove_temporal_by [halted_or_not]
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

-- kukw: tests TRACE_001.accepts_link, TRACE_001.no_program
formalizes LINK_002.greater as □ ⌜ ∀ a : node, halted a ∨ ¬ halted a ⌝ with halted_or_not

end DesugaredProgramTest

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

-- Many names of a model may be those of Lean's or Veil's constants, such as `State`,
-- `Mode`, `Inv`, `Max`, `cond`, `id` and `hash`: a variable is reported only when it is
-- called like a component, a parameter of the model or a variable that Veil binds.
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

-- kukw: tests TRACE_001.accepts_link, TRACE_001.ghost_state, TRACE_001.variable_names, TRACE_001.parameter_names
formalizes LINK_002.greater as □ ⌜ flag = true ∨ flag = false ⌝ with flag_always

end OwnStateTest
