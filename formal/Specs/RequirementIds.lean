module

public import Veil
public import Kukw.TraceLink
public import Requirements.Req

/-!
# Spec: the IDs of requirements

A model of how the requirements of a project are declared, withdrawn and linked
in the Lean modules of its formal package, and of the ID that `kukw next-id`
shows for an area. It formalizes `REQ_001` and `REQ_002`, together with
`Specs.RequirementIdText`, which gives the numbers and the text of IDs.

Each transition is one change to the modules that leaves every module building
without errors. A withdrawal may change two modules: it adds the withdrawal to
the module of the area and removes the declaration from the module that has it.
Lean rejects a module that imports two declarations of the same name, and the
commands of Kukw reject an area, a requirement or a withdrawal that conflicts
with what the module sees. So a change is a transition only if no module that
sees the changed module also sees a conflicting declaration: each action
requires this.

- `area` is the type of requirement areas, and `num` the type of the numbers of
  IDs, in a total order. An ID is an area and a number. The next number of an
  area is the least number greater than every number of the area that is
  declared or withdrawn. `Specs.RequirementIdText` shows that, for the numbers
  from `1`, it is the highest such number plus one, or `1` if there is none.
- `file` is the type of the modules, and `sees x y` says that the module `x` is
  `y` or imports it. The imports are fixed: a module that is added later is in
  the model from the start, empty.
- `used` is a ghost record of every ID that was ever declared or withdrawn. It
  is not part of the modules: the properties use it to say that an ID is never
  declared or shown again. The other ghost fields are flags that an action sets
  when it does what a requirement forbids, and the properties say that they are
  never set.

Assumptions, which Kukw cannot detect when they are broken:

- A withdrawal is never removed, so there is no action that removes one.
  `REQ_002` keeps an ID only as long as its withdrawal is not removed.
- A requirement leaves its module only by being withdrawn, so there is no action
  that removes a declaration without a withdrawal.
- The root module imports every module of requirements (`root_sees_all`).
  Without it, two modules that no module imports together can declare the same
  ID, and `kukw next-id` misses the IDs of a module that the root module does
  not import.

## Acceptance criteria

Each criterion of the requirements, numbered in the order of its `acceptance`,
and the properties that formalize it, in this module or in
`Specs.RequirementIdText`. What is left to the implementation and its tests is
at the boundary of the model: what `kukw next-id` prints and its exit status,
where it is run, when Kukw reads the build, and what Lean does with doc comments and names, which
a model of Kukw does not describe.

`REQ_001`:

- Statement, the next ID of a declared area: the prefix, an underscore, and the
  number after the highest number used, counting withdrawn IDs:
  `next_id_is_next`, `next_id_in_declared_area`, `next_id_unused` (the ID shown
  was never used), and the form of the ID `idText` with `idText_injective`.
- Criterion 1, it reads the modules that the root module imports, as they were
  last built: `next_id_is_next` reads what the root module sees; that it is run
  at the root of the project and reads `formal/`, that it reads the last build
  and does not build: tests.
- Criterion 2, it prints the ID alone on standard output and exits with status
  0: tests.
- Criterion 3, the highest number used plus one, gaps not filled:
  `next_id_is_next`, and `lt_nextNumber` and `nextNumber_le` for the numbers
  from `1`.
- Criterion 4, `001` if no ID is used: `next_id_is_next` (the least number),
  `nextNumber_nil`, `numberText_one` and `idText_nextNumber_nil`.
- Criterion 5, three digits and `1000` after `999`: `length_numberText_of_lt`,
  `numberText_of_le`, `numberText_999`, `numberText_1000`,
  `isDigit_of_mem_numberText` (only digits), `ofDigitChars_numberText` (the
  digits read back as the number, so the zeros are leading) and
  `numberText_injective` (one text per number).
- Criterion 6, an area that is not declared is an error:
  `next_id_in_declared_area`; the message on standard error and exit status 1:
  tests.
- Criterion 7, a working directory without a formal package in `formal/` is an
  error: tests.

`REQ_002`:

- Statement, a withdrawn requirement loses its content and its ID stays
  recorded, so that the ID is never declared again: `declared_or_withdrawn`,
  `never_redeclared`, `withdrawal_in_area_module`.
- Criterion 1, a withdrawal replaces the declaration in the module of its area,
  and one in another module is an error: `declared_or_withdrawn`,
  `withdrawal_in_area_module`; that it has a reason, and that a withdrawal
  without a reason is an error: tests.
- Criterion 2, declaring a withdrawn ID is an error, also in another module:
  `never_redeclared`, `declared_or_withdrawn` over all modules; withdrawing an
  ID twice is an error: `valid_withdrawal`.
- Criterion 3, a withdrawal names an ID of a declared area: `valid_withdrawal`;
  in the form of an ID: tests.
- Criterion 4, a `formalizes` link to a withdrawn requirement is an error:
  `link_declared`. Links in `-- kukw:` comments are not checked by Kukw.
- Criterion 5, withdrawn IDs count for the next ID: `next_id_unused`,
  `next_id_is_next`.

The invariants `used_recorded` and `recorded_used` are not criteria: the
properties rely on them.
-/

veil module RequirementIds

type area
type num
-- The Lean modules of the formal package.
type file
instantiate tot : TotalOrder num
open TotalOrder

-- `sees x y`: the module `x` is `y` or imports it, directly or not. The imports
-- do not change: a module that is added later is in the model from the start,
-- empty.
immutable relation sees : file → file → Bool
-- The root module `Requirements`, which `kukw next-id` reads.
immutable individual root : file

-- The area is declared with `requirement_area` in the module.
relation area_in : area → file → Bool
-- A requirement with the ID is declared with `requirement` in the module.
relation decl_in : area → num → file → Bool
-- The ID is withdrawn in the module.
relation wd_in : area → num → file → Bool
-- A spec links to the requirement with the ID with `formalizes`.
relation linked : area → num → Bool
-- Ghost: the ID was declared or withdrawn at some time.
relation used : area → num → Bool
-- Ghost: a requirement was declared with an ID that was used before.
individual redeclared : Bool
-- Ghost: `kukw next-id` showed an ID that was used before.
individual shown_used : Bool
-- Ghost: `kukw next-id` showed a number that is not the least number greater
-- than every number used in the area.
individual shown_not_next : Bool
-- Ghost: `kukw next-id` showed an ID of an area that is not declared.
individual shown_undeclared : Bool
-- Ghost: an ID was withdrawn although it was already withdrawn or its area is
-- not declared.
individual invalid_withdrawal : Bool

#gen_state

assumption [sees_refl] ∀ (x : file), sees x x
assumption [sees_trans] ∀ (x y z : file), sees x y ∧ sees y z → sees x z
-- The root module imports every module of requirements.
assumption [root_sees_all] ∀ (x : file), sees root x

-- The area, the requirement or the withdrawal is declared in some module.
ghost relation area_declared (a : area) := ∃ f, area_in a f
ghost relation declared (a : area) (n : num) := ∃ f, decl_in a n f
ghost relation withdrawn (a : area) (n : num) := ∃ f, wd_in a n f

after_init {
  area_in A F := false
  decl_in A N F := false
  wd_in A N F := false
  linked A N := false
  used A N := false
  redeclared := false
  shown_used := false
  shown_not_next := false
  shown_undeclared := false
  invalid_withdrawal := false
}

-- A change to the module `f` is accepted only if every module that imports `f`
-- still builds: Lean rejects a declaration that one of the modules it imports
-- already has, and so do the commands of Kukw for areas, requirements and
-- withdrawals, which see the modules that the module imports.

-- `requirement_area a` is added to the module `f`. It is rejected if a module
-- that sees `f` also sees a declaration of the area.
action declare_area (a : area) (f : file) {
  require ∀ x g, sees x f ∧ sees x g → ¬ area_in a g
  area_in a f := true
}

-- `requirement` is added with the ID `(a, n)` to the module `f`. The command
-- rejects an area that `f` does not see, and an ID that is declared or
-- withdrawn in a module that a module seeing `f` also sees.
action declare (a : area) (n : num) (f : file) {
  require ∃ g, sees f g ∧ area_in a g
  require ∀ x g, sees x f ∧ sees x g → ¬ decl_in a n g ∧ ¬ wd_in a n g
  if used a n then
    redeclared := true
  decl_in a n f := true
  used a n := true
}

-- The ID `(a, n)` is withdrawn in the module `f`, where its area is declared:
-- the withdrawal is added to `f`, and the declaration of its requirement, if
-- there is one, is removed from the module that has it. The withdrawal is
-- rejected in a module that does not declare the area, and for an ID that is
-- withdrawn in a module that a module seeing `f` also sees. `formalizes`
-- rejects a link to a withdrawn requirement, so the links to it are removed
-- before, with `unlink`. An ID that is not declared can also be withdrawn.
action withdraw (a : area) (n : num) (f : file) {
  require area_in a f
  require ∀ x g, sees x f ∧ sees x g → ¬ wd_in a n g
  require ¬ linked a n
  if withdrawn a n ∨ ¬ area_declared a then
    invalid_withdrawal := true
  decl_in a n G := false
  wd_in a n f := true
  used a n := true
}

-- A spec links to the requirement `(a, n)`. `formalizes` accepts only a declared requirement.
action link (a : area) (n : num) {
  require declared a n
  linked a n := true
}

-- A link to the requirement `(a, n)` is removed.
action unlink (a : area) (n : num) {
  linked a n := false
}

-- `kukw next-id a` shows the ID `(a, n)`. It reads the modules that the root
-- module sees. It fails for an area that is not declared there, and `n` is the
-- least number greater than every number of the area that is declared or
-- withdrawn there.
action show_next (a : area) (n : num) {
  require ∃ g, sees root g ∧ area_in a g
  require ∀ m g, sees root g ∧ (decl_in a m g ∨ wd_in a m g) → (le m n ∧ m ≠ n)
  require ∀ k, (∀ m g, sees root g ∧ (decl_in a m g ∨ wd_in a m g) → (le m k ∧ m ≠ k)) → le n k
  if used a n then
    shown_used := true
  if (∃ m, used a m ∧ le n m) ∨
      (∃ k, (∀ m, used a m → (le m k ∧ m ≠ k)) ∧ le k n ∧ k ≠ n) then
    shown_not_next := true
  if ¬ area_declared a then
    shown_undeclared := true
}

-- REQ_001 statement, REQ_002 criterion 5: the ID that `kukw next-id` shows was
-- never declared or withdrawn. It follows from `next_id_is_next`.
safety [next_id_unused] shown_used = false
-- REQ_001 statement and criteria 1, 3 and 4, REQ_002 criterion 5: the number
-- that `kukw next-id` shows is the least number greater than every number used
-- in the area, in any module, so gaps are not filled.
safety [next_id_is_next] shown_not_next = false
-- REQ_001 statement and criterion 6: `kukw next-id` shows no ID for an area that
-- is not declared.
safety [next_id_in_declared_area] shown_undeclared = false
-- REQ_002 statement and criterion 2: an ID that was declared or withdrawn, in
-- any module, is never declared again.
safety [never_redeclared] redeclared = false
-- REQ_002 statement and criteria 1 and 2: an ID is not both declared and
-- withdrawn, in the same or in different modules.
safety [declared_or_withdrawn] ¬ (decl_in A N F ∧ wd_in A N G)
-- REQ_002 statement and criterion 1: a withdrawal is in a module that declares
-- its area.
safety [withdrawal_in_area_module] wd_in A N F → area_in A F
-- REQ_002 criterion 4: a link names a requirement that is declared, so not
-- withdrawn.
safety [link_declared] linked A N → declared A N
-- REQ_002 criteria 2 and 3: an ID is withdrawn only once, and only in a declared
-- area.
safety [valid_withdrawal] invalid_withdrawal = false
-- The IDs that were used are exactly those that are declared or withdrawn:
-- nothing is removed without a trace. The properties above rely on them.
invariant [used_recorded] used A N → declared A N ∨ withdrawn A N
invariant [recorded_used] decl_in A N F ∨ wd_in A N F → used A N

#gen_spec

-- Module 0 is the root module; module 2 imports module 1.
#model_check { area := Fin 1, num := Fin 3, file := Fin 3 }
  { sees := fun x y => x == y || x == 0 || (x == 2 && y == 1), root := 0 }

#gen_theorems

-- The theorems that `#gen_theorems` adds for the initializer and every action.
-- Each of them assumes all properties and invariants before the step, so
-- together they prove that all of them hold in every reachable state, and each
-- requirement is linked to all of them.
formalizes REQ_001 with
  initializer_next_id_unused, declare_area_next_id_unused, declare_next_id_unused,
  withdraw_next_id_unused, link_next_id_unused, unlink_next_id_unused, show_next_next_id_unused,
  initializer_next_id_is_next, declare_area_next_id_is_next, declare_next_id_is_next,
  withdraw_next_id_is_next, link_next_id_is_next, unlink_next_id_is_next, show_next_next_id_is_next,
  initializer_next_id_in_declared_area, declare_area_next_id_in_declared_area,
  declare_next_id_in_declared_area, withdraw_next_id_in_declared_area,
  link_next_id_in_declared_area, unlink_next_id_in_declared_area,
  show_next_next_id_in_declared_area,
  initializer_never_redeclared, declare_area_never_redeclared, declare_never_redeclared,
  withdraw_never_redeclared, link_never_redeclared, unlink_never_redeclared,
  show_next_never_redeclared,
  initializer_declared_or_withdrawn, declare_area_declared_or_withdrawn,
  declare_declared_or_withdrawn, withdraw_declared_or_withdrawn, link_declared_or_withdrawn,
  unlink_declared_or_withdrawn, show_next_declared_or_withdrawn,
  initializer_withdrawal_in_area_module, declare_area_withdrawal_in_area_module,
  declare_withdrawal_in_area_module, withdraw_withdrawal_in_area_module,
  link_withdrawal_in_area_module, unlink_withdrawal_in_area_module,
  show_next_withdrawal_in_area_module,
  initializer_link_declared, declare_area_link_declared, declare_link_declared,
  withdraw_link_declared, link_link_declared, unlink_link_declared, show_next_link_declared,
  initializer_valid_withdrawal, declare_area_valid_withdrawal, declare_valid_withdrawal,
  withdraw_valid_withdrawal, link_valid_withdrawal, unlink_valid_withdrawal,
  show_next_valid_withdrawal,
  initializer_used_recorded, declare_area_used_recorded, declare_used_recorded,
  withdraw_used_recorded, link_used_recorded, unlink_used_recorded, show_next_used_recorded,
  initializer_recorded_used, declare_area_recorded_used, declare_recorded_used,
  withdraw_recorded_used, link_recorded_used, unlink_recorded_used, show_next_recorded_used
formalizes REQ_002 with
  initializer_next_id_unused, declare_area_next_id_unused, declare_next_id_unused,
  withdraw_next_id_unused, link_next_id_unused, unlink_next_id_unused, show_next_next_id_unused,
  initializer_next_id_is_next, declare_area_next_id_is_next, declare_next_id_is_next,
  withdraw_next_id_is_next, link_next_id_is_next, unlink_next_id_is_next, show_next_next_id_is_next,
  initializer_next_id_in_declared_area, declare_area_next_id_in_declared_area,
  declare_next_id_in_declared_area, withdraw_next_id_in_declared_area,
  link_next_id_in_declared_area, unlink_next_id_in_declared_area,
  show_next_next_id_in_declared_area,
  initializer_never_redeclared, declare_area_never_redeclared, declare_never_redeclared,
  withdraw_never_redeclared, link_never_redeclared, unlink_never_redeclared,
  show_next_never_redeclared,
  initializer_declared_or_withdrawn, declare_area_declared_or_withdrawn,
  declare_declared_or_withdrawn, withdraw_declared_or_withdrawn, link_declared_or_withdrawn,
  unlink_declared_or_withdrawn, show_next_declared_or_withdrawn,
  initializer_withdrawal_in_area_module, declare_area_withdrawal_in_area_module,
  declare_withdrawal_in_area_module, withdraw_withdrawal_in_area_module,
  link_withdrawal_in_area_module, unlink_withdrawal_in_area_module,
  show_next_withdrawal_in_area_module,
  initializer_link_declared, declare_area_link_declared, declare_link_declared,
  withdraw_link_declared, link_link_declared, unlink_link_declared, show_next_link_declared,
  initializer_valid_withdrawal, declare_area_valid_withdrawal, declare_valid_withdrawal,
  withdraw_valid_withdrawal, link_valid_withdrawal, unlink_valid_withdrawal,
  show_next_valid_withdrawal,
  initializer_used_recorded, declare_area_used_recorded, declare_used_recorded,
  withdraw_used_recorded, link_used_recorded, unlink_used_recorded, show_next_used_recorded,
  initializer_recorded_used, declare_area_recorded_used, declare_recorded_used,
  withdraw_recorded_used, link_recorded_used, unlink_recorded_used, show_next_recorded_used

end RequirementIds
