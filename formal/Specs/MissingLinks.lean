module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.Glossary
public import Specs.SpecLinks
public import Specs.TraceComments

/-!
# Spec: the links that the implementation leaves out

Which criteria and which terms no implementation is linked to, which declarations linked
to a term no implementation follows, which terms no criterion refers to, which terms
have more than one type or lack one, of which terms the propositions of a criterion do
not use the type, and which comments follow no definition of a criterion that they name,
as Lean functions on what `kukw check-links` sees of the formal base, on the comments
that it reads and on the glossary. It formalizes `TRACE_007`, and what `kukw
show-requirements` shows as missing (`VIEW_001`) for the criteria and the terms that it
shows. The tests of the implementation check the claim of each theorem with
representative values.

The formal base and the comments are those of `TraceComments`, and the glossary is that
of `Glossary`. That the references of the criteria are those of every slot of each
criterion of a declared requirement (`REQ_007.readable`), that a link to a term links a
type, as `formalizes` checks (`TRACE_006.rejects_other_declaration`), and the report
(`TRACE_007.report`), are at the boundary of the spec. So are the declarations that the
claim of a link names (`names`) and those that the type of a declaration names
(`signature`), which Lean gives (`TRACE_007.type_use`), and the definitions that a link
lets code follow (`followable`, `TRACE_005.followed_definitions`,
`TRACE_005.followed_model`, `TRACE_005.not_followed`).

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `TRACE_007`.
-/

public section

namespace MissingLinks

open FormalBases SpecLinks TraceComments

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
@[expose] def unfollowedDefinitions (links : List SpecLink) (comments : List (Comment Loc)) : List TermLink :=
  (linksToTerms links).filter fun l => ∀ x ∈ comments, l.declaration ∉ followedBy x

/-- The terms of `glossary` that `refs`, the references of the criteria, do not reach. -/
@[expose] def unreferencedTerms (glossary : List Glossary.Term) (refs : List String) : List Glossary.Term :=
  glossary.filter fun t => t.name ∉ Glossary.names (Glossary.reachedTerms glossary refs)

/-- The types that `links` link to the term `t`, in the order of the links. -/
@[expose] def linkedTypes (links : List SpecLink) (t : String) : List String :=
  ((linksToTerms links).filter (·.term = t)).map (·.declaration)

/-- The terms among `terms` to which more than one of `links` links, each with the types that are linked to it. -/
@[expose] def severalTypes (terms : List String) (links : List SpecLink) : List (String × List String) :=
  (terms.filter fun t => 1 < (linkedTypes links t).length).map fun t => (t, linkedTypes links t)

/-- The criteria at `modelChecked` or `proved` among `criteria`, each with the terms that its own text refers to, that refer to the term `t`. -/
@[expose] def formalCriteria (criteria : List (Criterion × List String)) (t : String) : List Criterion :=
  (criteria.filter fun c => (c.1.level = .modelChecked ∨ c.1.level = .proved) ∧ t ∈ c.2).map (·.1)

/-- The terms among `terms` to which none of `links` links a type and to which a criterion at `modelChecked` or `proved` refers, each with these criteria. -/
@[expose] def untypedTerms (terms : List String) (links : List SpecLink)
    (criteria : List (Criterion × List String)) : List (String × List Criterion) :=
  (terms.filter fun t => linkedTypes links t = [] ∧ formalCriteria criteria t ≠ []).map fun t =>
    (t, formalCriteria criteria t)

/-- Whether a link of what `linked` is states a claim that formalizes a criterion at the level `level`: at `proved`, a theorem or a temporal property, and at `modelChecked`, another property of a Veil model. -/
@[expose] def statesClaim : VerificationLevels.Level → Linked → Bool
  | .proved, .theorem _ | .proved, .modelTheorem _ | .proved, .temporal _ => true
  | .modelChecked, .property => true
  | _, _ => false

/-- The links among `links` whose claims formalize the criterion `c`. -/
@[expose] def claimsOf (links : List SpecLink) (c : Criterion) : List CriterionLink :=
  (linksToCriteria links).filter fun l => l.criterion = (c.requirementId, c.name) ∧ statesClaim c.level l.linked

/--
Whether the claim of the link `l` uses the type `d`: among the declarations
`names l` that the claim names, there is the type, or one in whose own type it
occurs, where `signature n` are the declarations that the type of `n` names.
-/
@[expose] def uses (names : CriterionLink → List String) (signature : String → List String) (l : CriterionLink)
    (d : String) : Bool :=
  (names l).any fun n => n == d || (signature n).contains d

/-- The criteria among `criteria`, each with the terms that its own text refers to, that refer to the term `t` and have a claim, but none that uses a type that is linked to `t`. -/
@[expose] def unusingCriteria (names : CriterionLink → List String) (signature : String → List String)
    (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String) : List Criterion :=
  (criteria.filter fun c => t ∈ c.2 ∧ claimsOf links c.1 ≠ [] ∧
    ∀ l ∈ claimsOf links c.1, ∀ d ∈ linkedTypes links t, uses names signature l d = false).map (·.1)

/-- The terms among `terms` to which one of `links` links a type that the claims of a criterion that refers to them do not use, each with these criteria. -/
@[expose] def unusedTypes (names : CriterionLink → List String) (signature : String → List String)
    (terms : List String) (links : List SpecLink) (criteria : List (Criterion × List String)) :
    List (String × List Criterion) :=
  (terms.filter fun t => linkedTypes links t ≠ [] ∧ unusingCriteria names signature links criteria t ≠ []).map fun t =>
    (t, unusingCriteria names signature links criteria t)

/--
The locations of the comments among `comments` that name a criterion among
`criteria` after `implements`, but after `follows` none of the definitions that the
links to the criterion let the code follow, each with the criterion. `followable l`
are the definitions that the link `l` lets it follow. A criterion without a claim
is not among them.
-/
@[expose] def missingFollows (followable : CriterionLink → List String) (links : List SpecLink)
    (criteria : List Criterion) (comments : List (Comment Loc)) : List (Loc × Criterion) :=
  comments.flatMap fun x =>
    (criteria.filter fun c => (c.requirementId, c.name) ∈ implementedBy x ∧ claimsOf links c ≠ [] ∧
      ∀ l ∈ linksToCriteria links, l.criterion = (c.requirementId, c.name) → ∀ d ∈ followable l, d ∉ followedBy x).map fun c => (x.loc, c)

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

/-- A criterion lacks an implementation exactly when no comment of the right form names it after `implements`, at every level. -/
theorem mem_missingImplementations {criteria : List Criterion} {comments : List (Comment Loc)} {id name : String}
    {level : VerificationLevels.Level} :
    ⟨id, name, level⟩ ∈ missingImplementations criteria comments ↔ ⟨id, name, level⟩ ∈ criteria ∧
      ∀ x ∈ comments, ∀ crs ds, x.read = some (.ok (.implements crs ds)) → (id, name) ∉ crs := by
  simp only [missingImplementations, List.mem_filter, decide_eq_true_eq, mem_implementedBy, not_exists, not_and]

/-- A term lacks an implementation exactly when no comment of the right form names it after `implements`. -/
theorem mem_unimplementedTerms {terms : List String} {comments : List (Comment Loc)} {t : String} :
    t ∈ unimplementedTerms terms comments ↔ t ∈ terms ∧
      ∀ x ∈ comments, ∀ ts ds, x.read = some (.ok (.implementsTerms ts ds)) → t ∉ ts := by
  simp only [unimplementedTerms, List.mem_filter, decide_eq_true_eq, mem_implementedTermsBy, not_exists, not_and]

/-- A declaration linked to a term is not followed exactly when no comment of the right form names it after `follows`. -/
theorem mem_unfollowedDefinitions {links : List SpecLink} {comments : List (Comment Loc)} {l : TermLink} :
    l ∈ unfollowedDefinitions links comments ↔ .term l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, ((∃ crs, x.read = some (.ok (.implements crs ds))) ∨
        ∃ ts, x.read = some (.ok (.implementsTerms ts ds))) → l.declaration ∉ ds := by
  simp only [unfollowedDefinitions, mem_linksToTerms, List.mem_filter, decide_eq_true_eq, mem_followedBy, not_exists, not_and]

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
theorem mem_linkedTypes {links : List SpecLink} {t d : String} :
    d ∈ linkedTypes links t ↔ .term ⟨t, d⟩ ∈ links := by
  simp only [linkedTypes, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_linksToTerms]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

/-- A term is reported with its types exactly when more than one link links to it. -/
theorem mem_severalTypes {terms : List String} {links : List SpecLink} {t : String} {ds : List String} :
    (t, ds) ∈ severalTypes terms links ↔
      t ∈ terms ∧ 1 < links.countP (fun | .term l => l.term = t | .criterion _ => false) ∧ ds = linkedTypes links t := by
  have count : (linkedTypes links t).length = links.countP (fun | .term l => l.term = t | .criterion _ => false) := by
    simp only [linkedTypes, linksToTerms, List.length_map]
    induction links with
    | nil => rfl
    | cons l links ih =>
      cases l with
      | criterion _ => simpa using ih
      | term l => by_cases h : l.term = t <;> simp_all
  simp only [severalTypes, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, h'⟩, rfl, rfl⟩
    exact ⟨h, count ▸ h', rfl⟩
  · rintro ⟨h, h', rfl⟩
    exact ⟨t, ⟨h, count.symm ▸ h'⟩, rfl, rfl⟩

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
theorem mem_untypedTerms {terms : List String} {links : List SpecLink}
    {criteria : List (Criterion × List String)} {t : String} {cs : List Criterion} :
    (t, cs) ∈ untypedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ d, .term ⟨t, d⟩ ∉ links) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t := by
  have none_iff : linkedTypes links t = [] ↔ ∀ d, SpecLink.term ⟨t, d⟩ ∉ links := by
    simp [List.eq_nil_iff_forall_not_mem, mem_linkedTypes]
  simp only [untypedTerms, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, hn, hc⟩, rfl, rfl⟩
    exact ⟨h, none_iff.mp hn, hc, rfl⟩
  · rintro ⟨h, hn, hc, rfl⟩
    exact ⟨t, ⟨h, none_iff.mpr hn, hc⟩, rfl, rfl⟩

/-! ## The use of the types -/

/-- The claims that formalize a criterion are, at `proved`, those of the linked theorems and temporal properties, and, at `modelChecked`, those of the linked properties. -/
theorem mem_claimsOf {links : List SpecLink} {c : Criterion} {l : CriterionLink} :
    l ∈ claimsOf links c ↔ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧
      ((c.level = .proved ∧ ((∃ s, l.linked = .theorem s ∨ l.linked = .modelTheorem s) ∨
          ∃ t : LinkedTemporalProperty, t.1 = l)) ∨
        (c.level = .modelChecked ∧ ∃ p : LinkedProperty, p.1 = l)) := by
  simp only [claimsOf, List.mem_filter, mem_linksToCriteria, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases hc : c.level <;> cases hl : l.linked <;> simp [statesClaim, hl]

/-- A claim uses a type exactly when it names the type, or a declaration in whose own type it occurs. -/
theorem uses_iff {names : CriterionLink → List String} {signature : String → List String} {l : CriterionLink}
    {d : String} : uses names signature l d = true ↔ d ∈ names l ∨ ∃ n ∈ names l, d ∈ signature n := by
  simp only [uses, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem]
  constructor
  · rintro ⟨n, hn, rfl | h⟩
    · exact .inl hn
    · exact .inr ⟨n, hn, h⟩
  · rintro (h | ⟨n, hn, h⟩)
    · exact ⟨d, h, .inl rfl⟩
    · exact ⟨n, hn, .inr h⟩

/-- A criterion does not use the type of a term exactly when its own text refers to the term, a claim formalizes it, and none of its claims uses a type that is linked to the term. -/
theorem mem_unusingCriteria {names : CriterionLink → List String} {signature : String → List String}
    {links : List SpecLink} {criteria : List (Criterion × List String)} {t : String} {c : Criterion} :
    c ∈ unusingCriteria names signature links criteria t ↔
      (∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs) ∧ claimsOf links c ≠ [] ∧
        ∀ l ∈ claimsOf links c, ∀ d, .term ⟨t, d⟩ ∈ links → uses names signature l d = false := by
  simp only [unusingCriteria, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_linkedTypes]
  constructor
  · rintro ⟨⟨_, refs⟩, ⟨h, ht, hc, hu⟩, rfl⟩
    exact ⟨⟨refs, h, ht⟩, hc, hu⟩
  · rintro ⟨⟨refs, h, ht⟩, hc, hu⟩
    exact ⟨(c, refs), ⟨h, ht, hc, hu⟩, rfl⟩

/-- A term is reported as not used exactly when a link links a type to it and a criterion does not use it, with these criteria. -/
theorem mem_unusedTypes {names : CriterionLink → List String} {signature : String → List String}
    {terms : List String} {links : List SpecLink} {criteria : List (Criterion × List String)} {t : String}
    {cs : List Criterion} :
    (t, cs) ∈ unusedTypes names signature terms links criteria ↔
      t ∈ terms ∧ (∃ d, .term ⟨t, d⟩ ∈ links) ∧ cs ≠ [] ∧ cs = unusingCriteria names signature links criteria t := by
  have some_iff : linkedTypes links t ≠ [] ↔ ∃ d, SpecLink.term ⟨t, d⟩ ∈ links := by
    simp [List.eq_nil_iff_forall_not_mem, mem_linkedTypes]
  simp only [unusedTypes, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, hn, hc⟩, rfl, rfl⟩
    exact ⟨h, some_iff.mp hn, hc, rfl⟩
  · rintro ⟨h, hn, hc, rfl⟩
    exact ⟨t, ⟨h, some_iff.mpr hn, hc⟩, rfl, rfl⟩

/-! ## The definitions that code follows -/

/-- Only a criterion at `modelChecked` or `proved` has a claim. -/
theorem level_of_claimsOf {links : List SpecLink} {c : Criterion} (h : claimsOf links c ≠ []) :
    c.level = .modelChecked ∨ c.level = .proved := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
  rcases (mem_claimsOf.mp hl).2.2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inr h
  · exact .inl h

/--
A comment is reported with a criterion exactly when it is a comment of
`implements` of the right form that names the criterion, the criterion is at
`modelChecked` or `proved` and has a claim, and the comment names after `follows` no
definition that a link to the criterion lets the code follow.
-/
theorem mem_missingFollows {followable : CriterionLink → List String} {links : List SpecLink}
    {criteria : List Criterion} {comments : List (Comment Loc)} {loc : Loc} {c : Criterion} :
    (loc, c) ∈ missingFollows followable links criteria comments ↔
      c ∈ criteria ∧ (c.level = .modelChecked ∨ c.level = .proved) ∧ claimsOf links c ≠ [] ∧
        ∃ x ∈ comments, x.loc = loc ∧ ∃ crs ds, x.read = some (.ok (.implements crs ds)) ∧
          (c.requirementId, c.name) ∈ crs ∧ ∀ l, .criterion l ∈ links → l.criterion = (c.requirementId, c.name) →
            ∀ d ∈ followable l, d ∉ ds := by
  simp only [missingFollows, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq,
    mem_linksToCriteria]
  constructor
  · rintro ⟨x, hx, c, ⟨hc, hi, hn, hf⟩, rfl, rfl⟩
    obtain ⟨crs, ds, hr, hi⟩ := mem_implementedBy.mp hi
    have hds : followedBy x = ds := by simp [followedBy, hr]
    exact ⟨hc, level_of_claimsOf hn, hn, x, hx, rfl, crs, ds, hr, hi, hds ▸ hf⟩
  · rintro ⟨hc, -, hn, x, hx, rfl, crs, ds, hr, hi, hf⟩
    have hds : followedBy x = ds := by simp [followedBy, hr]
    exact ⟨x, hx, c, ⟨hc, mem_implementedBy.mpr ⟨crs, ds, hr, hi⟩, hn, hds ▸ hf⟩, rfl, rfl⟩

/-! ## Comments of a wrong form -/

/-- A comment of a wrong form names nothing after `implements` and `follows`. -/
theorem named_malformed {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    implementedBy x = [] ∧ implementedTermsBy x = [] ∧ followedBy x = [] := by
  simp [implementedBy, implementedTermsBy, followedBy, h]

/-- A comment of a wrong form changes nothing in what lacks an implementation. -/
theorem missing_malformed {criteria : List Criterion} {terms : List String} {links : List SpecLink}
    {comments : List (Comment Loc)} {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    missingImplementations criteria (x :: comments) = missingImplementations criteria comments ∧
      unimplementedTerms terms (x :: comments) = unimplementedTerms terms comments ∧
      unfollowedDefinitions links (x :: comments) = unfollowedDefinitions links comments := by
  obtain ⟨h₁, h₂, h₃⟩ := named_malformed h
  simp [missingImplementations, unimplementedTerms, unfollowedDefinitions, h₁, h₂, h₃]

/-- A comment of a wrong form is not reported for a criterion whose definitions it does not follow. -/
theorem missingFollows_malformed {followable : CriterionLink → List String} {criteria : List Criterion}
    {links : List SpecLink} {comments : List (Comment Loc)} {x : Comment Loc} {e : String}
    (h : x.read = some (.error e)) :
    missingFollows followable links criteria (x :: comments) = missingFollows followable links criteria comments := by
  obtain ⟨h₁, -, -⟩ := named_malformed h
  simp [missingFollows, h₁]

end MissingLinks

end

section
open FormalBases SpecLinks TraceComments MissingLinks

formalizes TRACE_007.missing_implementation
  as ∀ (Loc : Type) (criteria : List Criterion) (comments : List (Comment Loc)) (id name : String)
      (level : VerificationLevels.Level),
    ⟨id, name, level⟩ ∈ missingImplementations criteria comments ↔ ⟨id, name, level⟩ ∈ criteria ∧
      ∀ x ∈ comments, ∀ crs ds, x.read = some (.ok (.implements crs ds)) → (id, name) ∉ crs
  with mem_missingImplementations
formalizes TRACE_007.unimplemented_term
  as ∀ (Loc : Type) (terms : List String) (comments : List (Comment Loc)) (t : String),
    t ∈ unimplementedTerms terms comments ↔ t ∈ terms ∧
      ∀ x ∈ comments, ∀ ts ds, x.read = some (.ok (.implementsTerms ts ds)) → t ∉ ts
  with mem_unimplementedTerms
formalizes TRACE_007.unfollowed_definition
  as ∀ (Loc : Type) (links : List SpecLink) (comments : List (Comment Loc)) (l : TermLink),
    l ∈ unfollowedDefinitions links comments ↔ .term l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, ((∃ crs, x.read = some (.ok (.implements crs ds))) ∨
        ∃ ts, x.read = some (.ok (.implementsTerms ts ds))) → l.declaration ∉ ds
  with mem_unfollowedDefinitions
formalizes TRACE_007.unreferenced_term
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ (refs : List String) (t : Glossary.Term),
      t ∈ unreferencedTerms glossary refs ↔ t ∈ glossary ∧ ¬ Glossary.Refers glossary refs t.name
  with mem_unreferencedTerms
formalizes TRACE_007.several_types
  as ∀ (terms : List String) (links : List SpecLink) (t : String) (ds : List String),
    (t, ds) ∈ severalTypes terms links ↔
      t ∈ terms ∧ 1 < links.countP (fun | .term l => l.term = t | .criterion _ => false) ∧ ds = linkedTypes links t
  with mem_severalTypes
formalizes TRACE_007.several_types
  as ∀ (links : List SpecLink) (t d : String), d ∈ linkedTypes links t ↔ .term ⟨t, d⟩ ∈ links
  with mem_linkedTypes
formalizes TRACE_007.untyped_term
  as ∀ (terms : List String) (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String)
      (cs : List Criterion),
    (t, cs) ∈ untypedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ d, .term ⟨t, d⟩ ∉ links) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t
  with mem_untypedTerms
formalizes TRACE_007.untyped_term
  as ∀ (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ formalCriteria criteria t ↔
      (c.level = .modelChecked ∨ c.level = .proved) ∧ ∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs
  with mem_formalCriteria
formalizes TRACE_007.unused_type
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (terms : List String)
      (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String) (cs : List Criterion),
    (t, cs) ∈ unusedTypes names signature terms links criteria ↔
      t ∈ terms ∧ (∃ d, .term ⟨t, d⟩ ∈ links) ∧ cs ≠ [] ∧ cs = unusingCriteria names signature links criteria t
  with mem_unusedTypes
formalizes TRACE_007.unused_type
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (links : List SpecLink)
      (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ unusingCriteria names signature links criteria t ↔
      (∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs) ∧ claimsOf links c ≠ [] ∧
        ∀ l ∈ claimsOf links c, ∀ d, .term ⟨t, d⟩ ∈ links → uses names signature l d = false
  with mem_unusingCriteria
formalizes TRACE_007.unused_type
  as ∀ (links : List SpecLink) (c : Criterion) (l : CriterionLink),
    l ∈ claimsOf links c ↔ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧
      ((c.level = .proved ∧ ((∃ s, l.linked = .theorem s ∨ l.linked = .modelTheorem s) ∨
          ∃ t : LinkedTemporalProperty, t.1 = l)) ∨
        (c.level = .modelChecked ∧ ∃ p : LinkedProperty, p.1 = l))
  with mem_claimsOf
formalizes TRACE_007.unused_type
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (l : CriterionLink) (d : String),
    uses names signature l d = true ↔ d ∈ names l ∨ ∃ n ∈ names l, d ∈ signature n
  with uses_iff
formalizes TRACE_007.missing_follows
  as ∀ (Loc : Type) (followable : CriterionLink → List String) (links : List SpecLink) (criteria : List Criterion)
      (comments : List (Comment Loc)) (loc : Loc) (c : Criterion),
    (loc, c) ∈ missingFollows followable links criteria comments ↔
      c ∈ criteria ∧ (c.level = .modelChecked ∨ c.level = .proved) ∧ claimsOf links c ≠ [] ∧
        ∃ x ∈ comments, x.loc = loc ∧ ∃ crs ds, x.read = some (.ok (.implements crs ds)) ∧
          (c.requirementId, c.name) ∈ crs ∧ ∀ l, .criterion l ∈ links → l.criterion = (c.requirementId, c.name) →
            ∀ d ∈ followable l, d ∉ ds
  with mem_missingFollows

end
