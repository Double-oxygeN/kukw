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
- The model has no field that only records what happened. The propositions name
  the actions themselves: `⟨ declare a n f ⟩` says that a step declares the ID
  `(a, n)` in the module `f`, and `◯` speaks of the state after a step.

Which module imports which is at the boundary of the spec: Lean gives it, and the
root module is the one that `kukw next-id` reads (`REQ_001.reads_requirements`). So are
the doc comments of the declarations (`REQ_002.reason_required`,
`REQ_003.rejects_no_statement`, `REQ_004.no_description`), and what is printed
(`REQ_001.prints_id`, `REQ_001.undeclared_error`).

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

The links at the end of the model state, for each acceptance criterion of
`REQ_001`, `REQ_002` and `REQ_004` that the model formalizes, the propositions
that formalize it, as formulas of Veil's linear temporal logic;
`Specs.RequirementIdText` links the theorems on numbers and text. A criterion
that says what a command reports as an error is formalized in one of two ways:

- `□ (⟨ a ⟩ → ⌜ P ⌝)`: whenever the action `a` is accepted, `P` holds before it,
  so it is not accepted where `P` fails.
- `□ ⌜ P ⌝`: the modules, which build without errors, never break `P`.

The invariants of the model support the proofs, and are linked to no criterion.
The formulas speak of the infinite runs of the model. No state is left out,
because every state has a next one: a link can always be removed.

Three ghost functions give the types that represent terms, which depend on the
state or on the imports: `UsedId`, the IDs that are declared or withdrawn, `Area`,
the areas that are declared, and `RequirementModules`, the modules that the root
module sees. That an area is told apart from the others by its prefix is not in
the model, whose areas have no prefix.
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

#gen_state

assumption [sees_refl] ∀ (x : file), sees x x
assumption [sees_trans] ∀ (x y z : file), sees x y ∧ sees y z → sees x z
-- The root module imports every module of requirements.
assumption [root_sees_all] ∀ (x : file), sees root x

-- The area, the requirement or the withdrawal is declared in some module.
ghost relation area_declared (a : area) := ∃ f, area_in a f
ghost relation declared (a : area) (n : num) := ∃ f, decl_in a n f
ghost relation withdrawn (a : area) (n : num) := ∃ f, wd_in a n f

-- The types that represent terms of the glossary: an ID in use, an area, and a
-- module of the requirements.
ghost function UsedId : Type := { i : area × num // declared i.1 i.2 ∨ withdrawn i.1 i.2 }
ghost function Area : Type := { a : area // area_declared a }
theory ghost function RequirementModules : Type := { f : file // sees root f }

after_init {
  area_in A F := false
  decl_in A N F := false
  wd_in A N F := false
  linked A N := false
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
  decl_in a n f := true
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
  decl_in a n G := false
  wd_in a n f := true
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
  pure ()
}

-- An ID is not both declared and withdrawn, in the same or in different modules.
invariant [declared_or_withdrawn] ¬ (decl_in A N F ∧ wd_in A N G)
-- A withdrawal is in a module that declares its area.
invariant [withdrawal_in_area_module] wd_in A N F → area_in A F
-- An area is declared in at most one module.
invariant [area_once] area_in A F ∧ area_in A G → F = G
-- A module that declares a requirement sees the declaration of its area.
invariant [declared_in_area] decl_in A N F → ∃ G, sees F G ∧ area_in A G
-- A link names a requirement that is declared.
invariant [link_declared] linked A N → declared A N

#gen_spec

-- Module 0 is the root module; module 2 imports module 1.
#model_check { area := Fin 1, num := Fin 3, file := Fin 3 }
  { sees := fun x y => x == y || x == 0 || (x == 2 && y == 1), root := 0 }

#gen_theorems

-- Every state has a next one: a link can always be removed, also one that is
-- not there.
prove_progress_by
  unfold NextStep
  rw [exists_comm]
  refine ⟨Label.unlink default default, ?_⟩
  simp only [NextTr, unlink.ext.tr]
  exact ⟨_, rfl⟩

-- The propositions that formalize the criteria.

-- The number that `kukw next-id` shows is greater than every number in use in the area.
temporal (only := verify) [next_id_above_used]
  □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ (∃ x : Area, x.1 = a ∧ ∃ f : RequirementModules, area_in a f.1) ∧
    ∀ i : UsedId, i.1.1 = a → ¬ le n i.1.2 ⌝))
prove_temporal_by [next_id_above_used]
  tclear hInit hNext
  tmonotone
  -- It says the same as the first condition of `show_next`, which confuses Veil.
  clear declare_dec_0
  simp only [UsedId, Area, RequirementModules, Subtype.exists, Subtype.forall, Prod.forall, exists_prop]
  -- `unveil_temporal` splits a conjunction, and leaves its second part abstract.
  have whole (p q : Prop) : (p ∧ q) = ¬ (p → ¬ q) := by simp
  simp only [whole]
  clear whole
  unveil_temporal
  have root_sees := hass.2.2
  have above := h.2.1
  have le_antisymm := tot.le_antisymm
  obtain ⟨g, seen, declared_in⟩ := h.1
  clear h hInv hass
  refine Classical.not_imp.mpr ⟨?_, ?_⟩
  · simpa using ⟨_, ⟨g, declared_in⟩, rfl, g, seen, declared_in⟩
  · grind

-- It is the least such number, so it is one more than the highest number in use, and gaps are not filled.
temporal (only := verify) [next_id_least]
  □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ ∀ k, (∀ i : UsedId, i.1.1 = a → ¬ le k i.1.2) → le n k ⌝))
prove_temporal_by [next_id_least]
  tclear hInit hNext
  tmonotone
  -- It says the same as the first condition of `show_next`, which confuses Veil.
  clear declare_dec_0
  simp only [UsedId, Subtype.forall, Prod.forall]
  unveil_temporal
  have root_sees := hass.2.2
  have above := h.2.1
  have least := h.2.2.1
  have le_antisymm := tot.le_antisymm
  have le_total := tot.le_total
  clear h hInv hass
  apply least
  intro m g _ used
  grind

-- The ID that `kukw next-id` shows is not in use.
temporal (only := verify) [next_id_unused]
  □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ (∃ x : Area, x.1 = a ∧ ∃ f : RequirementModules, area_in a f.1) ∧
    ¬ ∃ i : UsedId, i.1 = (a, n) ⌝))
prove_temporal_by [next_id_unused]
  tclear hInit hNext
  tmonotone
  -- It says the same as the first condition of `show_next`, which confuses Veil.
  clear declare_dec_0
  simp only [UsedId, Area, RequirementModules, Subtype.exists, exists_prop, exists_eq_right]
  -- `unveil_temporal` splits a conjunction, and leaves its second part abstract.
  have whole (p q : Prop) : (p ∧ q) = ¬ (p → ¬ q) := by simp
  simp only [whole]
  clear whole
  unveil_temporal
  have root_sees := hass.2.2
  have above := h.2.1
  obtain ⟨g, seen, declared_in⟩ := h.1
  clear h hInv hass
  refine Classical.not_imp.mpr ⟨?_, ?_⟩
  · simpa using ⟨_, ⟨g, declared_in⟩, rfl, g, seen, declared_in⟩
  · grind

-- `kukw next-id` shows an ID only for an area that is declared.
temporal (only := verify) [next_id_in_declared_area]
  □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ ∃ x : Area, x.1 = a ∧ ∃ f : RequirementModules, area_in a f.1 ⌝))
prove_temporal_by [next_id_in_declared_area]
  tclear hInit hNext
  tmonotone
  clear declare_dec_0
  simp only [Area, RequirementModules, Subtype.exists, exists_prop]
  unveil_temporal
  grind

-- A withdrawal is only in a module that declares its area.
temporal (only := verify) [withdrawals_in_area_module]
  □ ⌜ wd_in A N F → ∃ x : Area, x.1 = A ∧ area_in x.1 F ⌝
prove_temporal_by [withdrawals_in_area_module]
  tclear hInit hNext
  tmonotone
  simp only [Area, Subtype.exists, exists_prop]
  unveil_temporal
  grind

-- An ID is never both declared and withdrawn, whether in one module or in two.
temporal (only := verify) [never_declared_and_withdrawn]
  □ ⌜ ¬ (decl_in A N F ∧ wd_in A N G) ⌝
prove_temporal_by [never_declared_and_withdrawn]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

-- A requirement is declared only with an ID that is not in use, in any module.
temporal (only := verify) [never_redeclared]
  □ (∀ a, ∀ n, ∀ f, (⟨ declare a n f ⟩ → ⌜ ¬ ∃ i : UsedId, i.1 = (a, n) ⌝))
prove_temporal_by [never_redeclared]
  tclear hInit hNext
  tmonotone
  simp only [UsedId, Subtype.exists, exists_prop, exists_eq_right]
  unveil_temporal
  all_goals
    have accepted := fun g => h.2.1 th.root g (hass.2.2 _) (hass.2.2 _)
    clear h
    grind

-- An ID that is in use stays in use.
temporal (only := verify) [used_stays_used]
  ∀ a, ∀ n, □ (⌜ ∃ i : UsedId, i.1 = (a, n) ⌝ → ◯ ⌜ ∃ i : UsedId, i.1 = (a, n) ⌝)
prove_temporal_by [used_stays_used]
  tclear hInit hInv
  tintro a n
  tmonotone
  simp only [UsedId, Subtype.exists, exists_prop, exists_eq_right]
  unveil_temporal
  clear hass
  rcases hNext with ⟨x, y, h⟩ | ⟨x, y, z, h⟩ | ⟨x, y, z, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩ | ⟨x, y, h⟩
  · grind
  · grind
  · -- `withdraw`: the ID that is no longer declared is withdrawn.
    have withdrawn_now := h.2.2.2.2.2.1 a n z
    have decl_after := h.2.2.2.2.1
    have wd_after := h.2.2.2.2.2.1
    clear h
    grind
  all_goals grind

-- An ID is withdrawn only when it is not withdrawn yet.
temporal (only := verify) [withdrawn_once]
  □ (∀ a, ∀ n, ∀ f, (⟨ withdraw a n f ⟩ → ⌜ ¬ withdrawn a n ⌝))
prove_temporal_by [withdrawn_once]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  all_goals
    have accepted := fun g => h.2.1 th.root g (hass.2.2 _) (hass.2.2 _)
    clear h
    grind

-- An ID is withdrawn only when its area is declared.
temporal (only := verify) [withdrawal_area_declared]
  □ (∀ a, ∀ n, ∀ f, (⟨ withdraw a n f ⟩ → ⌜ ∃ x : Area, x.1 = a ⌝))
prove_temporal_by [withdrawal_area_declared]
  tclear hInit hNext
  tmonotone
  simp only [Area, Subtype.exists, exists_prop, exists_eq_right]
  unveil_temporal
  grind

-- A link never names a withdrawn requirement.
temporal (only := verify) [links_not_withdrawn]
  □ ⌜ linked A N → ¬ withdrawn A N ⌝
prove_temporal_by [links_not_withdrawn]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

-- A link names a requirement that is declared.
temporal (only := verify) [links_declared]
  □ ⌜ linked A N → declared A N ⌝
prove_temporal_by [links_declared]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

-- An area is declared only when it is not declared yet, in any module.
temporal (only := verify) [area_not_redeclared]
  □ (∀ a, ∀ f, (⟨ declare_area a f ⟩ → ⌜ ¬ ∃ x : Area, x.1 = a ⌝))
prove_temporal_by [area_not_redeclared]
  tclear hInit hNext
  tmonotone
  simp only [Area, Subtype.exists, exists_prop, exists_eq_right]
  unveil_temporal
  all_goals
    have accepted := fun g => h.1 th.root g (hass.2.2 _) (hass.2.2 _)
    clear h
    grind

-- An area is declared in at most one module.
temporal (only := verify) [areas_in_one_module]
  □ ⌜ area_in A F ∧ area_in A G → F = G ⌝
prove_temporal_by [areas_in_one_module]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

-- A module that declares a requirement sees the declaration of its area.
temporal (only := verify) [requirements_see_area]
  □ ⌜ decl_in A N F → ∃ x : Area, x.1 = A ∧ ∃ G, sees F G ∧ area_in x.1 G ⌝
prove_temporal_by [requirements_see_area]
  tclear hInit hNext
  tmonotone
  simp only [Area, Subtype.exists, exists_prop]
  unveil_temporal
  grind

-- The types that represent what the terms of the glossary name.
formalizes used_id with UsedId
formalizes area with Area
formalizes requirement_modules with RequirementModules

-- The links. Kukw finds the proof of each property: its theorem, the theorem that
-- every state has a next one, and every theorem that `#gen_theorems` adds for the
-- verification conditions of the model, which prove its invariants.
formalizes REQ_001.shows_next
  as □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ (∃ x : Area, x.1 = a ∧ ∃ f : RequirementModules, area_in a f.1) ∧
    ∀ i : UsedId, i.1.1 = a → ¬ le n i.1.2 ⌝))
  with next_id_above_used
formalizes REQ_001.shows_next
  as □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ ∀ k, (∀ i : UsedId, i.1.1 = a → ¬ le k i.1.2) → le n k ⌝))
  with next_id_least
formalizes REQ_001.fresh
  as □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ (∃ x : Area, x.1 = a ∧ ∃ f : RequirementModules, area_in a f.1) ∧
    ¬ ∃ i : UsedId, i.1 = (a, n) ⌝))
  with next_id_unused
formalizes REQ_001.undeclared_no_id
  as □ (∀ a, ∀ n, (⟨ show_next a n ⟩ → ⌜ ∃ x : Area, x.1 = a ∧ ∃ f : RequirementModules, area_in a f.1 ⌝))
  with next_id_in_declared_area
formalizes REQ_002.in_area_module
  as □ ⌜ wd_in A N F → ∃ x : Area, x.1 = A ∧ area_in x.1 F ⌝
  with withdrawals_in_area_module
formalizes REQ_002.not_declared
  as □ ⌜ ¬ (decl_in A N F ∧ wd_in A N G) ⌝
  with never_declared_and_withdrawn
formalizes REQ_002.never_redeclared
  as □ (∀ a, ∀ n, ∀ f, (⟨ declare a n f ⟩ → ⌜ ¬ ∃ i : UsedId, i.1 = (a, n) ⌝))
  with never_redeclared
formalizes REQ_002.never_redeclared
  as ∀ a, ∀ n, □ (⌜ ∃ i : UsedId, i.1 = (a, n) ⌝ → ◯ ⌜ ∃ i : UsedId, i.1 = (a, n) ⌝)
  with used_stays_used
formalizes REQ_002.withdrawn_once
  as □ (∀ a, ∀ n, ∀ f, (⟨ withdraw a n f ⟩ → ⌜ ¬ withdrawn a n ⌝))
  with withdrawn_once
formalizes REQ_002.declared_area
  as □ (∀ a, ∀ n, ∀ f, (⟨ withdraw a n f ⟩ → ⌜ ∃ x : Area, x.1 = a ⌝))
  with withdrawal_area_declared
formalizes REQ_002.no_link_to_withdrawn
  as □ ⌜ linked A N → ¬ withdrawn A N ⌝
  with links_not_withdrawn
formalizes REQ_002.no_link_to_withdrawn
  as □ ⌜ linked A N → declared A N ⌝
  with links_declared
formalizes REQ_004.declared_once
  as □ (∀ a, ∀ f, (⟨ declare_area a f ⟩ → ⌜ ¬ ∃ x : Area, x.1 = a ⌝))
  with area_not_redeclared
formalizes REQ_004.declared_once
  as □ ⌜ area_in A F ∧ area_in A G → F = G ⌝
  with areas_in_one_module
formalizes REQ_004.declared_area
  as □ ⌜ decl_in A N F → ∃ x : Area, x.1 = A ∧ ∃ G, sees F G ∧ area_in x.1 G ⌝
  with requirements_see_area

end RequirementIds
