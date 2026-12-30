module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.DeclarationKinds
public import Specs.FormalBases
public import Specs.SpecLinks
public import Specs.VerificationLevels

/-!
# Spec: the links of the specs to the criteria to be formalized

What `kukw check-links` reports about the links of the specs to the acceptance
criteria, as Lean functions on the criteria of the requirements, as `FormalBases`
gives them, and on the links of the specs with `formalizes`, with
what each links, as `SpecLinks` gives them. It formalizes `TRACE_003`. The tests
of the implementation check the claim of each theorem with representative values.

What a link links is at the boundary of the spec: whether a declaration is a
theorem, a property or a temporal property of a Veil model linked inside its
model, or another declaration of a Veil model linked inside that model, as
`formalizes` records it, which accepts nothing else, and whether a theorem is
about a Veil model, as the check finds it from the definitions that its
proposition uses (`TRACE_003.about_model`). So are where `kukw check-links` is
run (`TRACE_003.run_at_root`), what it says in its report (`TRACE_003.report`) and
its exit status (`TRACE_003.exit_status`).
-/

public section

namespace CriterionLinks

open DeclarationKinds FormalBases SpecLinks

/-- The criteria among `criteria` at `proved` that none of `links` links to. -/
@[expose] def unlinked (criteria : List Criterion) (links : List SpecLink) : List Criterion :=
  criteria.filter fun c => c.level == .proved && (linksToCriteria links).all (·.criterion != (c.requirementId, c.name))

/-- The criteria among `criteria` at `modelChecked` to which none of `links` links a property of a Veil model inside its model. -/
@[expose] def withoutProperty (criteria : List Criterion) (links : List SpecLink) : List Criterion :=
  criteria.filter fun c =>
    c.level == .modelChecked && (linksToCriteria links).all fun l => l.criterion != (c.requirementId, c.name) || l.linked != .property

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
@[expose] def disallowed (criteria : List Criterion) (links : List SpecLink) : List (Criterion × CriterionLink) :=
  criteria.flatMap fun c =>
    ((linksToCriteria links).filter fun l => l.criterion == (c.requirementId, c.name) && !allows c.level l.linked).map (c, ·)

/-! ## The criteria to be formalized that no spec covers -/

/-- A criterion is reported as linked by no spec exactly when it is at `proved` and no spec links to it. -/
theorem mem_unlinked {criteria : List Criterion} {links : List SpecLink} {c : Criterion} :
    c ∈ unlinked criteria links ↔ c ∈ criteria ∧ c.level = .proved ∧ ∀ l, .criterion l ∈ links → l.criterion ≠ (c.requirementId, c.name) := by
  simp [unlinked, mem_linksToCriteria]

/-- Nothing is reported as linked by no spec exactly when a spec links to every criterion at `proved`. -/
theorem unlinked_eq_nil {criteria : List Criterion} {links : List SpecLink} :
    unlinked criteria links = [] ↔ ∀ c ∈ criteria, c.level = .proved → ∃ l, .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) := by
  simp [unlinked, List.filter_eq_nil_iff, mem_linksToCriteria]

/-- A criterion below or above `proved` is never reported as linked by no spec. -/
theorem not_mem_unlinked_of_ne_proved {criteria : List Criterion} {links : List SpecLink} {c : Criterion}
    (h : c.level ≠ .proved) : c ∉ unlinked criteria links := by
  simp [mem_unlinked, h]

/-- A criterion is reported as model checked by no property exactly when it is at `modelChecked` and no property of a Veil model is linked to it inside its model. -/
theorem mem_withoutProperty {criteria : List Criterion} {links : List SpecLink} {c : Criterion} :
    c ∈ withoutProperty criteria links ↔
      c ∈ criteria ∧ c.level = .modelChecked ∧
        ¬ ∃ p : LinkedProperty, .criterion p.1 ∈ links ∧ p.1.criterion = (c.requirementId, c.name) := by
  simp only [withoutProperty, List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, mem_linksToCriteria]
  constructor
  · rintro ⟨hc, hl, h⟩
    exact ⟨hc, hl, fun ⟨p, hm, he⟩ => (h p.1 hm).elim (fun hne => hne he) fun hne => hne p.2⟩
  · rintro ⟨hc, hl, h⟩
    refine ⟨hc, hl, fun l hm => ?_⟩
    by_cases he : l.criterion = (c.requirementId, c.name)
    · exact .inr fun hp => h ⟨⟨l, hp⟩, hm, he⟩
    · exact .inl he

/-- A criterion that is not at `modelChecked` is never reported as model checked by no property. -/
theorem not_mem_withoutProperty_of_ne {criteria : List Criterion} {links : List SpecLink} {c : Criterion}
    (h : c.level ≠ .modelChecked) : c ∉ withoutProperty criteria links := by
  simp [mem_withoutProperty, h]

/-! ## The links that a level does not allow -/

/-- A link is reported, with its criterion, exactly when the level of the criterion does not allow it. -/
theorem mem_disallowed {criteria : List Criterion} {links : List SpecLink} {c : Criterion} {l : CriterionLink} :
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧ allows c.level l.linked = false := by
  simp only [disallowed, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', Prod.mk.injEq, mem_linksToCriteria]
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
theorem allows_proved {l : CriterionLink} :
    allows .proved l.linked = true ↔ (∃ s, l.linked = .theorem s) ∨ ∃ t : LinkedTemporalProperty, t.1 = l := by
  cases h : l.linked <;> simp [allows, h]

/-- A criterion at `proved` does not allow an `invariant` or a `safety` property of a Veil model. -/
theorem not_allows_proved_property {l : CriterionLink} {p : VeilProperty} (h : l.linked.kind? = some p.1) :
    allows .proved l.linked = false := by
  rw [p.2] at h
  cases hl : l.linked <;> simp_all [allows, Linked.kind?]

/-- A criterion at `proved` does not allow a theorem about a Veil model. -/
theorem not_allows_proved_modelTheorem (s : Bool) : allows .proved (.modelTheorem s) = false := rfl

end CriterionLinks

end

section
open DeclarationKinds FormalBases SpecLinks CriterionLinks

formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion),
    c ∈ unlinked criteria links ↔ c ∈ criteria ∧ c.level = .proved ∧ ∀ l, .criterion l ∈ links → l.criterion ≠ (c.requirementId, c.name)
  with mem_unlinked
formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (links : List SpecLink),
    unlinked criteria links = [] ↔ ∀ c ∈ criteria, c.level = .proved → ∃ l, .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name)
  with unlinked_eq_nil
formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion),
    c.level ≠ .proved → c ∉ unlinked criteria links
  with not_mem_unlinked_of_ne_proved

formalizes TRACE_003.no_property
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion),
    c ∈ withoutProperty criteria links ↔
      c ∈ criteria ∧ c.level = .modelChecked ∧
        ¬ ∃ p : LinkedProperty, .criterion p.1 ∈ links ∧ p.1.criterion = (c.requirementId, c.name)
  with mem_withoutProperty
formalizes TRACE_003.no_property
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion),
    c.level ≠ .modelChecked → c ∉ withoutProperty criteria links
  with not_mem_withoutProperty_of_ne

formalizes TRACE_003.outside_model
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion) (l : CriterionLink),
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧ allows c.level l.linked = false
  with mem_disallowed
formalizes TRACE_003.outside_model
  as ∀ linked : Linked, allows .modelChecked linked = true ↔ linked = .property ∨ linked = .modelDeclaration
  with allows_modelChecked

formalizes TRACE_003.not_proof
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion) (l : CriterionLink),
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧ allows c.level l.linked = false
  with mem_disallowed
formalizes TRACE_003.not_proof
  as ∀ l : CriterionLink,
    allows .proved l.linked = true ↔ (∃ s, l.linked = .theorem s) ∨ ∃ t : LinkedTemporalProperty, t.1 = l
  with allows_proved
formalizes TRACE_003.not_proof
  as ∀ (l : CriterionLink) (p : VeilProperty), l.linked.kind? = some p.1 → allows .proved l.linked = false
  with not_allows_proved_property

formalizes TRACE_003.model_theorem
  as ∀ (criteria : List Criterion) (links : List SpecLink) (c : Criterion) (l : CriterionLink),
    (c, l) ∈ disallowed criteria links ↔
      c ∈ criteria ∧ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧ allows c.level l.linked = false
  with mem_disallowed
formalizes TRACE_003.model_theorem as ∀ s : Bool, allows .proved (.modelTheorem s) = false with not_allows_proved_modelTheorem

end
