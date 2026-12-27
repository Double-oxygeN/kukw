module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.Glossary
public import Specs.TraceComments

/-!
# Spec: the links that the implementation leaves out

Which criteria and which terms no implementation is linked to, which
declarations linked to a term no implementation follows, which terms no
criterion refers to, and which terms have more than one type or lack one, as Lean functions on what `kukw check-links` sees of the
formal base, on the comments that it reads and on the glossary. It formalizes
`TRACE_007`, and what `kukw show-requirements` shows as missing (`VIEW_001`)
for the criteria and the terms that it shows. The tests of the implementation
check the claim of each theorem with representative values.

The formal base and the comments are those of `TraceComments`, and the glossary
is that of `Glossary`. That the references of the criteria are those of every
slot of each criterion of a declared requirement, that a link to a term links a
type, as `formalizes` checks, and the report, are at the boundary of the spec.

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `TRACE_007`.
-/

public section

namespace MissingLinks

open TraceComments

variable {Loc : Type}

/-- The criteria that a comment names after `implements`, if it is a trace link of the right form that names criteria. -/
@[expose] def implementedBy (c : Comment Loc) : List (String × String) :=
  match c.read with
  | some (.ok (.implements crs _)) => crs
  | _ => []

/-- The terms that a comment names after `implements`, if it is a trace link of the right form that names terms. -/
@[expose] def implementedTermsBy (c : Comment Loc) : List String :=
  match c.read with
  | some (.ok (.implementsTerms ts _)) => ts
  | _ => []

/-- The declarations that a comment names after `follows`, if it is a trace link of the right form. -/
@[expose] def followedBy (c : Comment Loc) : List String :=
  match c.read with
  | some (.ok (.implements _ ds)) => ds
  | some (.ok (.implementsTerms _ ds)) => ds
  | _ => []

/-- The criteria among `criteria` that no comment among `comments` names after `implements`. -/
@[expose] def missingImplementations (criteria : List Criterion) (comments : List (Comment Loc)) : List Criterion :=
  criteria.filter fun c => ∀ x ∈ comments, (c.requirementId, c.name) ∉ implementedBy x

/-- The terms among `terms` that no comment among `comments` names after `implements`. -/
@[expose] def unimplementedTerms (terms : List String) (comments : List (Comment Loc)) : List String :=
  terms.filter fun t => ∀ x ∈ comments, t ∉ implementedTermsBy x

/-- The links among `links` of a term to a declaration that no comment among `comments` names after `follows`. -/
@[expose] def unfollowedDefinitions (links : List (String × String)) (comments : List (Comment Loc)) :
    List (String × String) :=
  links.filter fun l => ∀ x ∈ comments, l.2 ∉ followedBy x

/-- The terms of `glossary` that `refs`, the references of the criteria, do not reach. -/
@[expose] def unreferencedTerms (glossary : List Glossary.Term) (refs : List String) : List Glossary.Term :=
  glossary.filter fun t => t.name ∉ Glossary.names (Glossary.reachedTerms glossary refs)

/-- The types that `links` link to the term `t`, in the order of the links. -/
@[expose] def linkedTypes (links : List (String × String)) (t : String) : List String :=
  (links.filter (·.1 = t)).map (·.2)

/-- The terms among `terms` to which more than one of `links` links, each with the types that are linked to it. -/
@[expose] def severalTypes (terms : List String) (links : List (String × String)) : List (String × List String) :=
  (terms.filter fun t => 1 < (linkedTypes links t).length).map fun t => (t, linkedTypes links t)

/-- The criteria at `modelChecked` or `proved` among `criteria`, each with the terms that its own text refers to, that refer to the term `t`. -/
@[expose] def formalCriteria (criteria : List (Criterion × List String)) (t : String) : List Criterion :=
  (criteria.filter fun c => (c.1.level = .modelChecked ∨ c.1.level = .proved) ∧ t ∈ c.2).map (·.1)

/-- The terms among `terms` to which none of `links` links a type and to which a criterion at `modelChecked` or `proved` refers, each with these criteria. -/
@[expose] def untypedTerms (terms : List String) (links : List (String × String))
    (criteria : List (Criterion × List String)) : List (String × List Criterion) :=
  (terms.filter fun t => linkedTypes links t = [] ∧ formalCriteria criteria t ≠ []).map fun t =>
    (t, formalCriteria criteria t)

/-! ## What a comment names -/

/-- The criteria that a comment names after `implements` are those of a comment of `implements` of the right form. -/
theorem mem_implementedBy {c : Comment Loc} {r : String × String} :
    r ∈ implementedBy c ↔ ∃ crs ds, c.read = some (.ok (.implements crs ds)) ∧ r ∈ crs := by
  unfold implementedBy
  split <;> simp_all

/-- The terms that a comment names after `implements` are those of a comment of `implements` of the right form. -/
theorem mem_implementedTermsBy {c : Comment Loc} {t : String} :
    t ∈ implementedTermsBy c ↔ ∃ ts ds, c.read = some (.ok (.implementsTerms ts ds)) ∧ t ∈ ts := by
  unfold implementedTermsBy
  split <;> simp_all

/-- The declarations that a comment names after `follows` are those of a comment of `implements` of the right form. -/
theorem mem_followedBy {c : Comment Loc} {d : String} :
    d ∈ followedBy c ↔ ∃ ds, ((∃ crs, c.read = some (.ok (.implements crs ds))) ∨
      ∃ ts, c.read = some (.ok (.implementsTerms ts ds))) ∧ d ∈ ds := by
  unfold followedBy
  split <;> simp_all

/-! ## What is missing -/

/-- A criterion lacks an implementation exactly when no comment of the right form names it after `implements`, whatever its level is. -/
theorem mem_missingImplementations {criteria : List Criterion} {comments : List (Comment Loc)} {c : Criterion} :
    c ∈ missingImplementations criteria comments ↔ c ∈ criteria ∧
      ∀ x ∈ comments, ∀ crs ds, x.read = some (.ok (.implements crs ds)) → (c.requirementId, c.name) ∉ crs := by
  simp only [missingImplementations, List.mem_filter, decide_eq_true_eq, mem_implementedBy, not_exists, not_and]

/-- A term lacks an implementation exactly when no comment of the right form names it after `implements`. -/
theorem mem_unimplementedTerms {terms : List String} {comments : List (Comment Loc)} {t : String} :
    t ∈ unimplementedTerms terms comments ↔ t ∈ terms ∧
      ∀ x ∈ comments, ∀ ts ds, x.read = some (.ok (.implementsTerms ts ds)) → t ∉ ts := by
  simp only [unimplementedTerms, List.mem_filter, decide_eq_true_eq, mem_implementedTermsBy, not_exists, not_and]

/-- A declaration linked to a term is not followed exactly when no comment of the right form names it after `follows`. -/
theorem mem_unfollowedDefinitions {links : List (String × String)} {comments : List (Comment Loc)}
    {l : String × String} :
    l ∈ unfollowedDefinitions links comments ↔ l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, ((∃ crs, x.read = some (.ok (.implements crs ds))) ∨
        ∃ ts, x.read = some (.ok (.implementsTerms ts ds))) → l.2 ∉ ds := by
  simp only [unfollowedDefinitions, List.mem_filter, decide_eq_true_eq, mem_followedBy, not_exists, not_and]

/-- A term is not referred to exactly when the references of the criteria do not refer to it, directly or through the definitions of other terms. -/
theorem mem_unreferencedTerms {ic : TraceCommentText.IdentChars} {glossary : List Glossary.Term}
    (h : Glossary.Declared ic glossary) {refs : List String} {t : Glossary.Term} :
    t ∈ unreferencedTerms glossary refs ↔ t ∈ glossary ∧ ¬ Glossary.Refers glossary refs t.name := by
  simp only [unreferencedTerms, List.mem_filter, decide_eq_true_eq, Glossary.names, List.mem_map, not_exists, not_and]
  refine and_congr_right fun ht => ⟨fun hn hr => ?_, fun hn s hs he => ?_⟩
  · exact hn t ((Glossary.mem_reachedTerms h).mpr ⟨ht, hr⟩) rfl
  · exact hn (he ▸ ((Glossary.mem_reachedTerms h).mp hs).2)

/-! ## The types of terms -/

/-- The types that are linked to a term are those of the links to it. -/
theorem mem_linkedTypes {links : List (String × String)} {t d : String} :
    d ∈ linkedTypes links t ↔ (t, d) ∈ links := by
  simp [linkedTypes]

/-- A term is reported with its types exactly when more than one link links to it. -/
theorem mem_severalTypes {terms : List String} {links : List (String × String)} {t : String} {ds : List String} :
    (t, ds) ∈ severalTypes terms links ↔
      t ∈ terms ∧ 1 < links.countP (·.1 = t) ∧ ds = linkedTypes links t := by
  simp only [severalTypes, linkedTypes, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
    List.length_map, List.countP_eq_length_filter]
  constructor
  · rintro ⟨_, ⟨h, h'⟩, rfl, rfl⟩
    exact ⟨h, h', rfl⟩
  · rintro ⟨h, h', rfl⟩
    exact ⟨t, ⟨h, h'⟩, rfl, rfl⟩

/-- The criteria that need a type of a term are those at `modelChecked` or `proved` whose own text refers to it. -/
theorem mem_formalCriteria {criteria : List (Criterion × List String)} {t : String} {c : Criterion} :
    c ∈ formalCriteria criteria t ↔
      (c.level = .modelChecked ∨ c.level = .proved) ∧ ∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs := by
  simp only [formalCriteria, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, refs⟩, ⟨h, hl, ht⟩, rfl⟩
    exact ⟨hl, refs, h, ht⟩
  · rintro ⟨hl, refs, h, ht⟩
    exact ⟨(c, refs), ⟨h, hl, ht⟩, rfl⟩

/-- A term is reported as represented by no type exactly when no link links to it and a criterion needs its type, with these criteria. -/
theorem mem_untypedTerms {terms : List String} {links : List (String × String)}
    {criteria : List (Criterion × List String)} {t : String} {cs : List Criterion} :
    (t, cs) ∈ untypedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ l ∈ links, l.1 ≠ t) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t := by
  have none_iff : linkedTypes links t = [] ↔ ∀ l ∈ links, l.1 ≠ t := by simp [linkedTypes]
  simp only [untypedTerms, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, hn, hc⟩, rfl, rfl⟩
    exact ⟨h, none_iff.mp hn, hc, rfl⟩
  · rintro ⟨h, hn, hc, rfl⟩
    exact ⟨t, ⟨h, none_iff.mpr hn, hc⟩, rfl, rfl⟩

/-! ## Comments of a wrong form -/

/-- A comment of a wrong form names nothing after `implements` and `follows`. -/
theorem named_malformed {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    implementedBy x = [] ∧ implementedTermsBy x = [] ∧ followedBy x = [] := by
  simp [implementedBy, implementedTermsBy, followedBy, h]

/-- A comment of a wrong form changes nothing in what lacks an implementation. -/
theorem missing_malformed {criteria : List Criterion} {terms : List String} {links : List (String × String)}
    {comments : List (Comment Loc)} {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    missingImplementations criteria (x :: comments) = missingImplementations criteria comments ∧
      unimplementedTerms terms (x :: comments) = unimplementedTerms terms comments ∧
      unfollowedDefinitions links (x :: comments) = unfollowedDefinitions links comments := by
  obtain ⟨h₁, h₂, h₃⟩ := named_malformed h
  simp [missingImplementations, unimplementedTerms, unfollowedDefinitions, h₁, h₂, h₃]

end MissingLinks

end

section
open TraceComments MissingLinks

formalizes TRACE_007.missing_implementation
  as ∀ (Loc : Type) (criteria : List Criterion) (comments : List (Comment Loc)) (c : Criterion),
    c ∈ missingImplementations criteria comments ↔ c ∈ criteria ∧
      ∀ x ∈ comments, ∀ crs ds, x.read = some (.ok (.implements crs ds)) → (c.requirementId, c.name) ∉ crs
  with mem_missingImplementations
formalizes TRACE_007.unimplemented_term
  as ∀ (Loc : Type) (terms : List String) (comments : List (Comment Loc)) (t : String),
    t ∈ unimplementedTerms terms comments ↔ t ∈ terms ∧
      ∀ x ∈ comments, ∀ ts ds, x.read = some (.ok (.implementsTerms ts ds)) → t ∉ ts
  with mem_unimplementedTerms
formalizes TRACE_007.unfollowed_definition
  as ∀ (Loc : Type) (links : List (String × String)) (comments : List (Comment Loc)) (l : String × String),
    l ∈ unfollowedDefinitions links comments ↔ l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, ((∃ crs, x.read = some (.ok (.implements crs ds))) ∨
        ∃ ts, x.read = some (.ok (.implementsTerms ts ds))) → l.2 ∉ ds
  with mem_unfollowedDefinitions
formalizes TRACE_007.unreferenced_term
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ (refs : List String) (t : Glossary.Term),
      t ∈ unreferencedTerms glossary refs ↔ t ∈ glossary ∧ ¬ Glossary.Refers glossary refs t.name
  with mem_unreferencedTerms
formalizes TRACE_007.several_types
  as ∀ (terms : List String) (links : List (String × String)) (t : String) (ds : List String),
    (t, ds) ∈ severalTypes terms links ↔
      t ∈ terms ∧ 1 < links.countP (·.1 = t) ∧ ds = linkedTypes links t
  with mem_severalTypes
formalizes TRACE_007.several_types
  as ∀ (links : List (String × String)) (t d : String), d ∈ linkedTypes links t ↔ (t, d) ∈ links
  with mem_linkedTypes
formalizes TRACE_007.untyped_term
  as ∀ (terms : List String) (links : List (String × String)) (criteria : List (Criterion × List String)) (t : String)
      (cs : List Criterion),
    (t, cs) ∈ untypedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ l ∈ links, l.1 ≠ t) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t
  with mem_untypedTerms
formalizes TRACE_007.untyped_term
  as ∀ (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ formalCriteria criteria t ↔
      (c.level = .modelChecked ∨ c.level = .proved) ∧ ∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs
  with mem_formalCriteria

end
