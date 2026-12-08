module

public import Veil
public import Kukw.TraceLink
public import Requirements.Req

/-!
# Spec: the IDs of requirements

A model of how the requirements of a project are declared, withdrawn and linked,
and of the ID that `kukw next-id` shows for an area. It formalizes `REQ_001` and
`REQ_002`.

Each transition is one change to the modules of the formal package that builds
without errors. The commands of Kukw reject a change that would make the
requirements inconsistent, such as declaring an ID that is withdrawn, so such a
change is not a transition: each action requires what the commands check.

- `area` is the type of requirement areas, and `num` the type of the numbers of
  IDs, in a total order. An ID is an area and a number. The next number of an
  area is the least number greater than every number of the area that is
  declared or withdrawn: in the numbers of IDs, the highest such number plus
  one, or the first number if there is none.
- `used` is a ghost record of every ID that was ever declared or withdrawn. It is
  not part of the modules of the formal package: the properties use it to say
  that an ID is never declared or shown again. The other ghost fields are flags
  that an action sets when it does what a requirement forbids, and the
  properties say that they are never set.

Assumptions, which Kukw cannot detect when they are broken:

- A withdrawal is never removed, so there is no action that removes one.
  `REQ_002` keeps an ID only as long as its withdrawal is not removed.
- A requirement leaves its module only by being withdrawn, so there is no action
  that removes a declaration without a withdrawal.

## Acceptance criteria

Each criterion of the requirements, numbered in the order of its `acceptance`,
and the properties that formalize it. What a property cannot state, because the
model has no modules, no builds, no text and no output, is left to the
implementation and its tests.

`REQ_001`:

- Statement, the next ID of a declared area: the prefix, an underscore, and the
  number after the highest number used, counting withdrawn IDs:
  `next_id_is_next`, `next_id_in_declared_area`, and `next_id_unused` (the ID
  shown was never used); the form of the ID: tests.
- Criterion 1, it reads the modules that the root module imports, as they were
  last built: tests. The state of the model is the last build.
- Criterion 2, it prints the ID alone on standard output and exits with status
  0: tests.
- Criterion 3, the highest number used plus one, gaps not filled:
  `next_id_is_next`.
- Criterion 4, `001` if no ID is used: `next_id_is_next` (the least number); how
  it is written: tests.
- Criterion 5, three digits and `1000` after `999`: tests.
- Criterion 6, an area that is not declared is an error:
  `next_id_in_declared_area`; the message on standard error and exit status 1:
  tests.

`REQ_002`:

- Statement, a withdrawn requirement loses its content and its ID stays
  recorded, so that the ID is never declared again: `declared_or_withdrawn`,
  `never_redeclared`; that the ID is recorded in the module of its area: tests.
- Criterion 1, a withdrawal replaces the declaration: `declared_or_withdrawn`;
  that it is written in the module of its area with a reason, and that a
  withdrawal without a reason is an error: tests.
- Criterion 2, declaring a withdrawn ID is an error: `never_redeclared`, also in
  another module: tests; withdrawing an ID twice is an error:
  `valid_withdrawal`; an ID is not both declared and withdrawn:
  `declared_or_withdrawn`.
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
instantiate tot : TotalOrder num
open TotalOrder

-- The area is declared with `requirement_area`.
relation area_declared : area → Bool
-- A requirement with the ID is declared with `requirement`.
relation declared : area → num → Bool
-- The ID is withdrawn.
relation withdrawn : area → num → Bool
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

after_init {
  area_declared A := false
  declared A N := false
  withdrawn A N := false
  linked A N := false
  used A N := false
  redeclared := false
  shown_used := false
  shown_not_next := false
  shown_undeclared := false
  invalid_withdrawal := false
}

-- `requirement_area a` is added. The command rejects an area that is already declared.
action declare_area (a : area) {
  require ¬ area_declared a
  area_declared a := true
}

-- `requirement` is added with the ID `(a, n)`. The command rejects an area that
-- is not declared, and an ID that is declared or withdrawn.
action declare (a : area) (n : num) {
  require area_declared a
  require ¬ declared a n
  require ¬ withdrawn a n
  if used a n then
    redeclared := true
  declared a n := true
  used a n := true
}

-- The ID `(a, n)` is withdrawn: the declaration of its requirement, if there is
-- one, is replaced by a withdrawal. The withdrawal is rejected for an area that
-- is not declared and for an ID that is already withdrawn. `formalizes` rejects
-- a link to a withdrawn requirement, so the links to it are removed in the same
-- change. An ID that is not declared can also be withdrawn.
action withdraw (a : area) (n : num) {
  require area_declared a
  require ¬ withdrawn a n
  require ¬ linked a n
  if withdrawn a n ∨ ¬ area_declared a then
    invalid_withdrawal := true
  declared a n := false
  withdrawn a n := true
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

-- `kukw next-id a` shows the ID `(a, n)`. It fails for an area that is not
-- declared, and `n` is the least number greater than every number of the area
-- that is declared or withdrawn.
action show_next (a : area) (n : num) {
  require area_declared a
  require ∀ m, (declared a m ∨ withdrawn a m) → (le m n ∧ m ≠ n)
  require ∀ k, (∀ m, (declared a m ∨ withdrawn a m) → (le m k ∧ m ≠ k)) → le n k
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
-- REQ_001 statement and criteria 3 and 4, REQ_002 criterion 5: the number that `kukw next-id`
-- shows is the least number greater than every number used in the area, so gaps
-- are not filled.
safety [next_id_is_next] shown_not_next = false
-- REQ_001 statement and criterion 6: `kukw next-id` shows no ID for an area that is not declared.
safety [next_id_in_declared_area] shown_undeclared = false
-- REQ_002 statement and criterion 2: an ID that was declared or withdrawn is
-- never declared again.
safety [never_redeclared] redeclared = false
-- REQ_002 statement and criteria 1 and 2: an ID is not both declared and
-- withdrawn.
safety [declared_or_withdrawn] ¬ (declared A N ∧ withdrawn A N)
-- REQ_002 criterion 4: a link names a requirement that is declared, so not
-- withdrawn.
safety [link_declared] linked A N → declared A N
-- REQ_002 criteria 2 and 3: an ID is withdrawn only once, and only in a declared
-- area.
safety [valid_withdrawal] invalid_withdrawal = false
-- The IDs that were used are exactly those that are declared or withdrawn:
-- nothing is removed without a trace. The properties above rely on them.
invariant [used_recorded] used A N → declared A N ∨ withdrawn A N
invariant [recorded_used] declared A N ∨ withdrawn A N → used A N

#gen_spec

#model_check { area := Fin 2, num := Fin 3 } { }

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
