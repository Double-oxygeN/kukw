module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.SpecLinks
public import Specs.VerificationLevels

/-!
# Spec: the links of the specs to the criteria to be formalized

What `kukw check-links` reports about the links of the specs to the acceptance
criteria, as Lean functions on the criteria of the requirements, with their
verification levels, and on the links of the specs with `formalizes`, with
what each links, as `SpecLinks` gives them. It formalizes `TRACE_003`. The tests
of the implementation check the claim of each theorem with representative values.

What a link links is at the boundary of the spec: whether a declaration is a
theorem, a property or a temporal property of a Veil model linked inside its
model, or another declaration of a Veil model linked inside that model, as
`formalizes` records it, which accepts nothing else, and whether a theorem is
about a Veil model, as the check finds it from the definitions that its
proposition uses. So are where `kukw check-links` is
run, what it reads and its exit status.
-/

public section

namespace CriterionLinks

open SpecLinks

/-- An acceptance criterion: the ID of its requirement and its name, such as `CORE_001` and `prints_version`, and its verification level. -/
structure Criterion where
  name : String × String
  level : VerificationLevels.Level
  deriving DecidableEq

/-- The criteria among `criteria` at `proved` that none of `links` links to. -/
@[expose] def unlinked (criteria : List Criterion) (links : List CriterionLink) : List Criterion :=
  criteria.filter fun c => c.level == .proved && links.all (·.criterion != c.name)

/-- The criteria among `criteria` at `modelChecked` to which none of `links` links a property of a Veil model inside its model. -/
@[expose] def withoutProperty (criteria : List Criterion) (links : List CriterionLink) : List Criterion :=
  criteria.filter fun c =>
    c.level == .modelChecked && links.all fun l => l.criterion != c.name || l.linked != .property

/--
Whether a criterion at the level `level` allows a link of what `linked` is: at
`modelChecked`, only declarations of a Veil model linked inside that model, and
at `proved`, only theorems that are not about a Veil model, and temporal
properties of a Veil model linked inside its model with their formulas.
-/
@[expose] def allows : VerificationLevels.Level → Linked → Bool
  | .modelChecked, .property | .modelChecked, .modelDeclaration => true
  | .proved, .theorem _ | .proved, .temporal _ => true
  | .modelChecked, _ | .proved, _ => false
  | _, _ => true

/-- The links among `links` that the level of their criterion, among `criteria`, does not allow, each with its criterion. -/
@[expose] def disallowed (criteria : List Criterion) (links : List CriterionLink) : List (Criterion × CriterionLink) :=
  criteria.flatMap fun c =>
    (links.filter fun l => l.criterion == c.name && !allows c.level l.linked).map (c, ·)

/-! ## The criteria to be formalized that no spec covers -/

/-- A criterion is reported as linked by no spec exactly when it is at `proved` and no spec links to it. -/
theorem mem_unlinked {criteria : List Criterion} {links : List CriterionLink} {c : Criterion} :
    c ∈ unlinked criteria links ↔ c ∈ criteria ∧ c.level = .proved ∧ ∀ l ∈ links, l.criterion ≠ c.name := by
  simp [unlinked]

/-- Nothing is reported as linked by no spec exactly when a spec links to every criterion at `proved`. -/
theorem unlinked_eq_nil {criteria : List Criterion} {links : List CriterionLink} :
    unlinked criteria links = [] ↔ ∀ c ∈ criteria, c.level = .proved → ∃ l ∈ links, l.criterion = c.name := by
  simp [unlinked, List.filter_eq_nil_iff]

/-- A criterion below or above `proved` is never reported as linked by no spec. -/
theorem not_mem_unlinked_of_ne_proved {criteria : List Criterion} {links : List CriterionLink} {c : Criterion}
    (h : c.level ≠ .proved) : c ∉ unlinked criteria links := by
  simp [mem_unlinked, h]

/-- A criterion is reported as model checked by no property exactly when it is at `modelChecked` and no property of a Veil model is linked to it inside its model. -/
theorem mem_withoutProperty {criteria : List Criterion} {links : List CriterionLink} {c : Criterion} :
    c ∈ withoutProperty criteria links ↔
      c ∈ criteria ∧ c.level = .modelChecked ∧ ∀ l ∈ links, l.criterion = c.name → l.linked ≠ .property := by
  simp only [withoutProperty, List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hc, hl, h⟩
    exact ⟨hc, hl, fun l hm he => (h l hm).resolve_left fun hne => hne he⟩
  · rintro ⟨hc, hl, h⟩
    refine ⟨hc, hl, fun l hm => ?_⟩
    by_cases he : l.criterion = c.name
    · exact .inr (h l hm he)
    · exact .inl he

/-- A criterion that is not at `modelChecked` is never reported as model checked by no property. -/
theorem not_mem_withoutProperty_of_ne {criteria : List Criterion} {links : List CriterionLink} {c : Criterion}
    (h : c.level ≠ .modelChecked) : c ∉ withoutProperty criteria links := by
  simp [mem_withoutProperty, h]

/-! ## The links that a level does not allow -/

/-- A link is reported, with its criterion, exactly when the level of the criterion does not allow it. -/
theorem mem_disallowed {criteria : List Criterion} {links : List CriterionLink} {c : Criterion} {l : CriterionLink} :
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ l ∈ links ∧ l.criterion = c.name ∧ allows c.level l.linked = false := by
  simp only [disallowed, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc', l', ⟨hl', he, ha⟩, rfl, rfl⟩
    exact ⟨hc', hl', he, ha⟩
  · rintro ⟨hc, hl, he, ha⟩
    exact ⟨c, hc, l, ⟨hl, he, ha⟩, rfl, rfl⟩

/-- A criterion at `modelChecked` allows exactly the declarations of a Veil model linked inside that model: its properties and its other declarations. -/
theorem allows_modelChecked {linked : Linked} :
    allows .modelChecked linked = true ↔ linked = .property ∨ linked = .modelDeclaration := by
  cases linked <;> simp [allows]

/-- A criterion at `proved` allows exactly the theorems that are not about a Veil model, and the temporal properties of a Veil model linked inside its model with their formulas. -/
theorem allows_proved {linked : Linked} :
    allows .proved linked = true ↔ (∃ s, linked = .theorem s) ∨ ∃ p, linked = .temporal p := by
  cases linked <;> simp [allows]

/-- A criterion at `proved` does not allow a theorem about a Veil model. -/
theorem not_allows_proved_modelTheorem (s : Bool) : allows .proved (.modelTheorem s) = false := rfl

end CriterionLinks

end

section
open SpecLinks CriterionLinks

formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion),
    c ∈ unlinked criteria links ↔ c ∈ criteria ∧ c.level = .proved ∧ ∀ l ∈ links, l.criterion ≠ c.name
  with mem_unlinked
formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (links : List CriterionLink),
    unlinked criteria links = [] ↔ ∀ c ∈ criteria, c.level = .proved → ∃ l ∈ links, l.criterion = c.name
  with unlinked_eq_nil
formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion),
    c.level ≠ .proved → c ∉ unlinked criteria links
  with not_mem_unlinked_of_ne_proved

formalizes TRACE_003.no_property
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion),
    c ∈ withoutProperty criteria links ↔
      c ∈ criteria ∧ c.level = .modelChecked ∧ ∀ l ∈ links, l.criterion = c.name → l.linked ≠ .property
  with mem_withoutProperty
formalizes TRACE_003.no_property
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion),
    c.level ≠ .modelChecked → c ∉ withoutProperty criteria links
  with not_mem_withoutProperty_of_ne

formalizes TRACE_003.outside_model
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion) (l : CriterionLink),
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ l ∈ links ∧ l.criterion = c.name ∧ allows c.level l.linked = false
  with mem_disallowed
formalizes TRACE_003.outside_model
  as ∀ linked : Linked, allows .modelChecked linked = true ↔ linked = .property ∨ linked = .modelDeclaration
  with allows_modelChecked

formalizes TRACE_003.not_proof
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion) (l : CriterionLink),
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ l ∈ links ∧ l.criterion = c.name ∧ allows c.level l.linked = false
  with mem_disallowed
formalizes TRACE_003.not_proof
  as ∀ linked : Linked, allows .proved linked = true ↔ (∃ s, linked = .theorem s) ∨ ∃ p, linked = .temporal p
  with allows_proved

formalizes TRACE_003.model_theorem
  as ∀ (criteria : List Criterion) (links : List CriterionLink) (c : Criterion) (l : CriterionLink),
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ l ∈ links ∧ l.criterion = c.name ∧ allows c.level l.linked = false
  with mem_disallowed
formalizes TRACE_003.model_theorem as ∀ s : Bool, allows .proved (.modelTheorem s) = false with not_allows_proved_modelTheorem

end
