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

Left to the implementation and its tests, because the model has no modules, no
builds, no text and no output:

- `REQ_001`: how the number is written (`001`, `1000`); that `kukw next-id`
  reads the modules that the root module imports, as they were last built (the
  state of the model is the last build); that it prints the ID alone on
  standard output and exits with status 0; and that it fails with an error on
  standard error and exit status 1 for an area that is not declared, which the
  model only shows as `show_next` not being possible.
- `REQ_002`: the reason in the doc comment of a withdrawal; that a withdrawal is
  written in the module of its area, in the same form as an ID; that a withdrawn
  ID is rejected also in another module; and links in `-- kukw:` comments,
  which are not checked by Kukw (only `formalizes` is modeled, as `linked`).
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
}

-- REQ_001: the ID that `kukw next-id` shows was never declared or withdrawn.
safety [next_id_unused] shown_used = false
-- REQ_001: the number that `kukw next-id` shows is the least number greater than
-- every number used in the area, so gaps are not filled.
safety [next_id_is_next] shown_not_next = false
-- REQ_002: an ID that was declared or withdrawn is never declared again.
safety [never_redeclared] redeclared = false
-- REQ_002: an ID is not both declared and withdrawn.
safety [declared_or_withdrawn] ¬ (declared A N ∧ withdrawn A N)
-- REQ_002: a link names a requirement that is declared, so not withdrawn.
safety [link_declared] linked A N → declared A N
-- REQ_002: an ID is withdrawn only once, and only in a declared area.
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
