module

public import Veil
public import Kukw.TraceLink
public import Requirements.Req

/-!
# Spec: the IDs of requirements

A model of how the requirements of a project are declared, withdrawn and linked
in the Lean modules of its formal base, and of the ID that `kukw next-id`
shows for an area. It formalizes `REQ_001`, `REQ_002` and `REQ_004`, together
with `Specs.RequirementIdText`, which gives the numbers and the text of IDs.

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

- The declaration of an area is never removed, so there is no action that
  removes one. `declared_in_area` holds only as long as the area of a
  requirement stays declared.
- A withdrawal is never removed, so there is no action that removes one.
  `REQ_002` keeps an ID only as long as its withdrawal is not removed.
- A requirement leaves its module only by being withdrawn, so there is no action
  that removes a declaration without a withdrawal.
- The root module imports every module of requirements (`root_sees_all`).
  Without it, two modules that no module imports together can declare the same
  ID or the same area, and `kukw next-id` misses the IDs of a module that the
  root module does not import. `area_once` rests on it.

## Acceptance criteria

The links at the end of the model name, for each acceptance criterion of
`REQ_001`, `REQ_002` and `REQ_004` that the model formalizes, the properties
that formalize it;
`Specs.RequirementIdText` links the theorems on numbers and text. The proof of
each property is every theorem that `#gen_theorems` adds, since each of them
assumes all properties and invariants. The invariants `used_recorded` and
`recorded_used` formalize no criterion: the properties rely on them.

The ghost relations `declared` and `withdrawn` carry the meaning of the term
`used_id` together. The ghost record `used` does not: it is about the past, and
only the two invariants say that it agrees with what the modules declare. The
actions that set the ghost flags of `never_redeclared`, `next_id_unused` and
`next_id_is_next` use `used`, so these properties reach the meaning of the term
through `used_recorded` and `recorded_used`: an ID is in `used` exactly when it
is `declared` or `withdrawn`.
-/

veil module RequirementIds

type area
type num
-- The Lean modules of the formal base.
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
-- Ghost: an ID was withdrawn although it was already withdrawn.
individual rewithdrawn : Bool
-- Ghost: an ID was withdrawn although its area is not declared.
individual withdrawn_undeclared : Bool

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
  rewithdrawn := false
  withdrawn_undeclared := false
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
  if withdrawn a n then
    rewithdrawn := true
  if ¬ area_declared a then
    withdrawn_undeclared := true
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

-- The ID that `kukw next-id` shows was never declared or withdrawn. It follows
-- from `next_id_is_next`.
safety [next_id_unused] shown_used = false
-- The number that `kukw next-id` shows is the least number greater than every
-- number used in the area, in any module, so gaps are not filled.
safety [next_id_is_next] shown_not_next = false
-- `kukw next-id` shows no ID for an area that is not declared.
safety [next_id_in_declared_area] shown_undeclared = false
-- An ID that was declared or withdrawn, in any module, is never declared again.
safety [never_redeclared] redeclared = false
-- An ID is not both declared and withdrawn, in the same or in different modules.
safety [declared_or_withdrawn] ¬ (decl_in A N F ∧ wd_in A N G)
-- A withdrawal is in a module that declares its area.
safety [withdrawal_in_area_module] wd_in A N F → area_in A F
-- An area is declared in at most one module.
safety [area_once] area_in A F ∧ area_in A G → F = G
-- A module that declares a requirement sees the declaration of its area.
safety [declared_in_area] decl_in A N F → ∃ G, sees F G ∧ area_in A G
-- A link names a requirement that is declared, so not withdrawn.
safety [link_declared] linked A N → declared A N
-- An ID is withdrawn only once.
safety [withdrawn_once] rewithdrawn = false
-- An ID is withdrawn only in a declared area.
safety [withdrawal_area_declared] withdrawn_undeclared = false
-- The IDs that were used are exactly those that are declared or withdrawn:
-- nothing is removed without a trace. The properties above rely on them.
invariant [used_recorded] used A N → declared A N ∨ withdrawn A N
invariant [recorded_used] decl_in A N F ∨ wd_in A N F → used A N

#gen_spec

-- Module 0 is the root module; module 2 imports module 1.
#model_check { area := Fin 1, num := Fin 3, file := Fin 3 }
  { sees := fun x y => x == y || x == 0 || (x == 2 && y == 1), root := 0 }

#gen_theorems

-- The definitions that carry the meaning of a term of the glossary.
formalizes used_id with declared, withdrawn

-- The properties that formalize the criteria. Kukw finds their proof: every
-- theorem that `#gen_theorems` adds for the verification conditions of the model.
formalizes REQ_001.shows_next with next_id_is_next
formalizes REQ_001.fresh with next_id_unused
formalizes REQ_001.undeclared_no_id with next_id_in_declared_area
formalizes REQ_002.in_area_module with withdrawal_in_area_module
formalizes REQ_002.not_declared with declared_or_withdrawn
formalizes REQ_002.never_redeclared with never_redeclared
formalizes REQ_002.withdrawn_once with withdrawn_once
formalizes REQ_002.declared_area with withdrawal_area_declared
formalizes REQ_002.no_link_to_withdrawn with link_declared
formalizes REQ_004.declared_once with area_once
formalizes REQ_004.declared_area with declared_in_area

end RequirementIds
