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
  IDs, in a total order. An ID is an area and a number. The model does not
  compute the next number: `show_next` shows any number greater than every
  number of the area that is declared or withdrawn, of which the highest number
  plus one is one. How the number is written (`001`, `1000`) is checked by the
  tests of the implementation.
- `used` is a ghost record of every ID that was ever declared or withdrawn. It is
  not part of the modules of the formal package: the properties use it to say
  that an ID is never declared or shown again.

Assumptions, which Kukw cannot detect when they are broken:

- A withdrawal is never removed, so there is no action that removes one.
  `REQ_002` keeps an ID only as long as its withdrawal is not removed.
- A requirement leaves its module only by being withdrawn, so there is no action
  that removes a declaration without a withdrawal.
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

#gen_state

after_init {
  area_declared A := false
  declared A N := false
  withdrawn A N := false
  linked A N := false
  used A N := false
  redeclared := false
  shown_used := false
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
-- declared, and `n` is greater than every number of the area that is declared
-- or withdrawn.
action show_next (a : area) (n : num) {
  require area_declared a
  require ∀ m, (declared a m ∨ withdrawn a m) → (le m n ∧ m ≠ n)
  if used a n then
    shown_used := true
}

-- REQ_001: the ID that `kukw next-id` shows was never declared or withdrawn.
safety [next_id_unused] shown_used = false
-- REQ_002: an ID that was declared or withdrawn is never declared again.
safety [never_redeclared] redeclared = false
-- REQ_002: an ID is not both declared and withdrawn.
safety [declared_or_withdrawn] ¬ (declared A N ∧ withdrawn A N)
-- REQ_002: a link names a requirement that is declared, so not withdrawn.
safety [link_declared] linked A N → declared A N
-- Every ID that was used is still declared or withdrawn: nothing is removed
-- without a trace. The properties above rely on it.
invariant [used_recorded] used A N → declared A N ∨ withdrawn A N

#gen_spec

#model_check { area := Fin 2, num := Fin 3 } { }

#gen_theorems

-- The theorems that `#gen_theorems` adds for the initializer and every action,
-- for the properties of each requirement and the invariant they rely on.
formalizes REQ_001 with
  initializer_next_id_unused, declare_area_next_id_unused, declare_next_id_unused,
  withdraw_next_id_unused, link_next_id_unused, unlink_next_id_unused, show_next_next_id_unused,
  initializer_used_recorded, declare_area_used_recorded, declare_used_recorded,
  withdraw_used_recorded, link_used_recorded, unlink_used_recorded, show_next_used_recorded
formalizes REQ_002 with
  initializer_never_redeclared, declare_area_never_redeclared, declare_never_redeclared,
  withdraw_never_redeclared, link_never_redeclared, unlink_never_redeclared,
  show_next_never_redeclared,
  initializer_declared_or_withdrawn, declare_area_declared_or_withdrawn,
  declare_declared_or_withdrawn, withdraw_declared_or_withdrawn, link_declared_or_withdrawn,
  unlink_declared_or_withdrawn, show_next_declared_or_withdrawn,
  initializer_link_declared, declare_area_link_declared, declare_link_declared,
  withdraw_link_declared, link_link_declared, unlink_link_declared, show_next_link_declared,
  initializer_used_recorded, declare_area_used_recorded, declare_used_recorded,
  withdraw_used_recorded, link_used_recorded, unlink_used_recorded, show_next_used_recorded

end RequirementIds
