module

public import Kukw.TraceLink
public import Requirements.Trace

/-!
# Spec: the criteria to be formalized that no spec links to

Which acceptance criteria `kukw check-links` reports, as a Lean function on the
criteria of the requirements, with their marks, and the criteria that specs
link to with `formalizes`. It formalizes `TRACE_003`. The tests of the
implementation check the claim of each theorem with representative values.

Where `kukw check-links` is run, what it reads and its exit status are at the
boundary of the spec.
-/

public section

namespace CriterionLinks

/-- How a criterion is verified, or `none` for a criterion of a requirement that is not formalized. -/
inductive Mark where
  | formalized
  | tested
  | none
  deriving DecidableEq

/-- An acceptance criterion: its full name, such as `CORE_001.prints_version`, and its mark. -/
structure Criterion where
  name : String
  mark : Mark
  deriving DecidableEq

/-- The criteria among `criteria` that are marked `formalized` and that no link names, among `linked`. -/
@[expose] def unlinked (criteria : List Criterion) (linked : List String) : List Criterion :=
  criteria.filter fun c => c.mark == .formalized && !linked.contains c.name

/-- A criterion is reported exactly when it is marked `formalized` and no spec links to it. -/
theorem mem_unlinked {criteria : List Criterion} {linked : List String} {c : Criterion} :
    c ∈ unlinked criteria linked ↔ c ∈ criteria ∧ c.mark = .formalized ∧ c.name ∉ linked := by
  simp [unlinked]

/-- Nothing is reported exactly when every criterion marked `formalized` is linked. -/
theorem unlinked_eq_nil {criteria : List Criterion} {linked : List String} :
    unlinked criteria linked = [] ↔ ∀ c ∈ criteria, c.mark = .formalized → c.name ∈ linked := by
  simp [unlinked, List.filter_eq_nil_iff]

/-- A criterion marked `tested` is never reported. -/
theorem not_mem_unlinked_of_tested {criteria : List Criterion} {linked : List String} {c : Criterion}
    (h : c.mark = .tested) : c ∉ unlinked criteria linked := by
  simp [mem_unlinked, h]

end CriterionLinks

end

section
open CriterionLinks

formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (linked : List String) (c : Criterion),
    c ∈ unlinked criteria linked ↔ c ∈ criteria ∧ c.mark = .formalized ∧ c.name ∉ linked
  with mem_unlinked
formalizes TRACE_003.reported
  as ∀ (criteria : List Criterion) (linked : List String),
    unlinked criteria linked = [] ↔ ∀ c ∈ criteria, c.mark = .formalized → c.name ∈ linked
  with unlinked_eq_nil
formalizes TRACE_003.tested_not_checked
  as ∀ (criteria : List Criterion) (linked : List String) (c : Criterion),
    c.mark = .tested → c ∉ unlinked criteria linked
  with not_mem_unlinked_of_tested

end
