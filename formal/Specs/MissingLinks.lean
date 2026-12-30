module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.Glossary
public import Specs.SpecLinks
public import Specs.TraceComments

/-!
# Spec: the links that the implementation leaves out

Of which criteria no implementation follows a predicate, a function or an action, which declarations linked to
a term no implementation follows, which terms no criterion refers to, which terms have
more than one declaration or lack one, and of which terms the propositions of a
criterion do not use the declaration, as Lean functions on what `kukw check-links` sees of the formal base,
on the comments that it reads and on the glossary. It formalizes `TRACE_007`, and what `kukw
show-requirements` shows as missing (`VIEW_001`) for the criteria and the terms that it
shows. The tests of the implementation check the claim of each theorem with
representative values.

The formal base and the comments are those of `TraceComments`, and the glossary is that
of `Glossary`. That the references of the criteria are those of every slot of each
criterion of a declared requirement (`REQ_007.readable`), that a link to a term links no
claim, as `formalizes` checks (`TRACE_006.rejects_claim`), and the report
(`TRACE_007.report`, `TRACE_007.unused_hint`), are at the boundary of the spec. So are the declarations that the
claim of a link names (`names`) and those that the type of a declaration names
(`signature`), which Lean gives (`TRACE_007.declaration_use`), and the declarations that show
that the criterion of a link is implemented (`shows`, `TRACE_007.shows_implementation`), which
are among the words of its claim (`TRACE_007.written_words`).

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `TRACE_007`.
-/

public section

namespace MissingLinks

open FormalBases SpecLinks TraceComments

variable {Loc : Type}

/-- The declarations that a comment names after `follows`, if it is a trace link of the right form. -/
@[expose] def followedBy (c : Comment Loc) : List String :=
  match c.read with
  | some (.ok (.follows ds)) => ds
  | _ => []

/-- The links among `links` of a term to a declaration that no comment among `comments` names after `follows`. -/
@[expose] def unfollowedDeclarations (links : List SpecLink) (comments : List (Comment Loc)) : List TermLink :=
  (linksToTerms links).filter fun l => ∀ x ∈ comments, l.declaration ∉ followedBy x

/-- The terms of `glossary` that `refs`, the references of the criteria, do not reach. -/
@[expose] def unreferencedTerms (glossary : List Glossary.Term) (refs : List String) : List Glossary.Term :=
  glossary.filter fun t => t.name ∉ Glossary.names (Glossary.reachedTerms glossary refs)

/-- The declarations that `links` link to the term `t`, in the order of the links. -/
@[expose] def linkedDeclarations (links : List SpecLink) (t : String) : List String :=
  ((linksToTerms links).filter (·.term = t)).map (·.declaration)

/-- The terms among `terms` to which more than one of `links` links, each with the declarations that are linked to it. -/
@[expose] def severalDeclarations (terms : List String) (links : List SpecLink) : List (String × List String) :=
  (terms.filter fun t => 1 < (linkedDeclarations links t).length).map fun t => (t, linkedDeclarations links t)

/-- The criteria at `modelChecked` or `proved` among `criteria`, each with the terms that its own text refers to, that refer to the term `t`. -/
@[expose] def formalCriteria (criteria : List (Criterion × List String)) (t : String) : List Criterion :=
  (criteria.filter fun c => (c.1.level = .modelChecked ∨ c.1.level = .proved) ∧ t ∈ c.2).map (·.1)

/-- The terms among `terms` to which none of `links` links a declaration and to which a criterion at `modelChecked` or `proved` refers, each with these criteria. -/
@[expose] def unrepresentedTerms (terms : List String) (links : List SpecLink)
    (criteria : List (Criterion × List String)) : List (String × List Criterion) :=
  (terms.filter fun t => linkedDeclarations links t = [] ∧ formalCriteria criteria t ≠ []).map fun t =>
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
Whether the claim of the link `l` uses the declaration `d`: among the declarations
`names l` that the claim names, or writes as a field or a constructor of a type that it names, there is `d`, or one in whose own type it occurs, where `signature n` are the declarations that the type of `n` names.
-/
@[expose] def uses (names : CriterionLink → List String) (signature : String → List String) (l : CriterionLink)
    (d : String) : Bool :=
  (names l).any fun n => n == d || (signature n).contains d

/-- The criteria among `criteria`, each with the terms that its own text refers to, that refer to the term `t` and have a claim, but none that uses a declaration that is linked to `t`. -/
@[expose] def unusingCriteria (names : CriterionLink → List String) (signature : String → List String)
    (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String) : List Criterion :=
  (criteria.filter fun c => t ∈ c.2 ∧ claimsOf links c.1 ≠ [] ∧
    ∀ l ∈ claimsOf links c.1, ∀ d ∈ linkedDeclarations links t, uses names signature l d = false).map (·.1)

/-- The terms among `terms` to which one of `links` links a declaration that the claims of a criterion that refers to them do not use, each with these criteria. -/
@[expose] def unusedDeclarations (names : CriterionLink → List String) (signature : String → List String)
    (terms : List String) (links : List SpecLink) (criteria : List (Criterion × List String)) :
    List (String × List Criterion) :=
  (terms.filter fun t => linkedDeclarations links t ≠ [] ∧ unusingCriteria names signature links criteria t ≠ []).map fun t =>
    (t, unusingCriteria names signature links criteria t)

/--
The criteria among `criteria` that a claim formalizes, and for which no comment among
`comments` names after `follows` a declaration that shows that they are implemented.
`shows l` are the declarations that show it for the link `l`. A criterion
without a claim is not among them.
-/
@[expose] def missingImplementations (shows : CriterionLink → List String) (links : List SpecLink)
    (criteria : List Criterion) (comments : List (Comment Loc)) : List Criterion :=
  criteria.filter fun c => claimsOf links c ≠ [] ∧
    ∀ l ∈ linksToCriteria links, l.criterion = (c.requirementId, c.name) → ∀ d ∈ shows l, ∀ x ∈ comments, d ∉ followedBy x

/-! ## What a comment names -/

/-- The declarations that a comment names after `follows` are those of a comment of `follows` of the right form. -/
theorem mem_followedBy {c : Comment Loc} {d : String} :
    d ∈ followedBy c ↔ ∃ ds, c.read = some (.ok (.follows ds)) ∧ d ∈ ds := by
  unfold followedBy
  split <;> simp_all

/-! ## What is missing -/

/-- A declaration linked to a term is not followed exactly when no comment of the right form names it after `follows`. -/
theorem mem_unfollowedDeclarations {links : List SpecLink} {comments : List (Comment Loc)} {l : TermLink} :
    l ∈ unfollowedDeclarations links comments ↔ .term l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, x.read = some (.ok (.follows ds)) → l.declaration ∉ ds := by
  simp only [unfollowedDeclarations, mem_linksToTerms, List.mem_filter, decide_eq_true_eq, mem_followedBy, not_exists, not_and]

/-- A term is not referred to exactly when the references of the criteria do not refer to it, directly or through the definitions of other terms. -/
theorem mem_unreferencedTerms {ic : TraceCommentText.IdentChars} {glossary : List Glossary.Term}
    (h : Glossary.Declared ic glossary) {refs : List String} {t : Glossary.Term} :
    t ∈ unreferencedTerms glossary refs ↔ t ∈ glossary ∧ ¬ Glossary.Refers glossary refs t.name := by
  simp only [unreferencedTerms, List.mem_filter, decide_eq_true_eq, Glossary.names, List.mem_map, not_exists, not_and]
  refine and_congr_right fun ht => ⟨fun hn hr => ?_, fun hn s hs he => ?_⟩
  · exact hn t ((Glossary.mem_reachedTerms h).mpr ⟨ht, hr⟩) rfl
  · exact hn (he ▸ ((Glossary.mem_reachedTerms h).mp hs).2)

/-! ## The declarations of terms -/

/-- The declarations that are linked to a term are those of the links to it. -/
theorem mem_linkedDeclarations {links : List SpecLink} {t d : String} :
    d ∈ linkedDeclarations links t ↔ .term ⟨t, d⟩ ∈ links := by
  simp only [linkedDeclarations, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_linksToTerms]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

/-- A term is reported with its declarations exactly when more than one link links to it. -/
theorem mem_severalDeclarations {terms : List String} {links : List SpecLink} {t : String} {ds : List String} :
    (t, ds) ∈ severalDeclarations terms links ↔
      t ∈ terms ∧ 1 < links.countP (fun | .term l => l.term = t | .criterion _ => false) ∧ ds = linkedDeclarations links t := by
  have count : (linkedDeclarations links t).length = links.countP (fun | .term l => l.term = t | .criterion _ => false) := by
    simp only [linkedDeclarations, linksToTerms, List.length_map]
    induction links with
    | nil => rfl
    | cons l links ih =>
      cases l with
      | criterion _ => simpa using ih
      | term l => by_cases h : l.term = t <;> simp_all
  simp only [severalDeclarations, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, h'⟩, rfl, rfl⟩
    exact ⟨h, count ▸ h', rfl⟩
  · rintro ⟨h, h', rfl⟩
    exact ⟨t, ⟨h, count.symm ▸ h'⟩, rfl, rfl⟩

/-- The criteria that need a declaration of a term are those at `modelChecked` or `proved` whose own text refers to it. -/
theorem mem_formalCriteria {criteria : List (Criterion × List String)} {t : String} {c : Criterion} :
    c ∈ formalCriteria criteria t ↔
      (c.level = .modelChecked ∨ c.level = .proved) ∧ ∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs := by
  simp only [formalCriteria, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, refs⟩, ⟨h, hl, ht⟩, rfl⟩
    exact ⟨hl, refs, h, ht⟩
  · rintro ⟨hl, refs, h, ht⟩
    exact ⟨(c, refs), ⟨h, hl, ht⟩, rfl⟩

/-- A term is reported as represented by no declaration exactly when no link links to it and a criterion needs one, with these criteria. -/
theorem mem_unrepresentedTerms {terms : List String} {links : List SpecLink}
    {criteria : List (Criterion × List String)} {t : String} {cs : List Criterion} :
    (t, cs) ∈ unrepresentedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ d, .term ⟨t, d⟩ ∉ links) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t := by
  have none_iff : linkedDeclarations links t = [] ↔ ∀ d, SpecLink.term ⟨t, d⟩ ∉ links := by
    simp [List.eq_nil_iff_forall_not_mem, mem_linkedDeclarations]
  simp only [unrepresentedTerms, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, hn, hc⟩, rfl, rfl⟩
    exact ⟨h, none_iff.mp hn, hc, rfl⟩
  · rintro ⟨h, hn, hc, rfl⟩
    exact ⟨t, ⟨h, none_iff.mpr hn, hc⟩, rfl, rfl⟩

/-! ## The use of the declarations -/

/-- The claims that formalize a criterion are, at `proved`, those of the linked theorems and temporal properties, and, at `modelChecked`, those of the linked properties. -/
theorem mem_claimsOf {links : List SpecLink} {c : Criterion} {l : CriterionLink} :
    l ∈ claimsOf links c ↔ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧
      ((c.level = .proved ∧ ((∃ s, l.linked = .theorem s ∨ l.linked = .modelTheorem s) ∨
          ∃ t : LinkedTemporalProperty, t.1 = l)) ∨
        (c.level = .modelChecked ∧ ∃ p : LinkedProperty, p.1 = l)) := by
  simp only [claimsOf, List.mem_filter, mem_linksToCriteria, decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases hc : c.level <;> cases hl : l.linked <;> simp [statesClaim, hl]

/-- A claim uses a declaration exactly when it names it, or a declaration in whose own type it occurs. -/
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

/-- A criterion does not use the declaration of a term exactly when its own text refers to the term, a claim formalizes it, and none of its claims uses a declaration that is linked to the term. -/
theorem mem_unusingCriteria {names : CriterionLink → List String} {signature : String → List String}
    {links : List SpecLink} {criteria : List (Criterion × List String)} {t : String} {c : Criterion} :
    c ∈ unusingCriteria names signature links criteria t ↔
      (∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs) ∧ claimsOf links c ≠ [] ∧
        ∀ l ∈ claimsOf links c, ∀ d, .term ⟨t, d⟩ ∈ links → uses names signature l d = false := by
  simp only [unusingCriteria, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_linkedDeclarations]
  constructor
  · rintro ⟨⟨_, refs⟩, ⟨h, ht, hc, hu⟩, rfl⟩
    exact ⟨⟨refs, h, ht⟩, hc, hu⟩
  · rintro ⟨⟨refs, h, ht⟩, hc, hu⟩
    exact ⟨(c, refs), ⟨h, ht, hc, hu⟩, rfl⟩

/-- A term is reported as not used exactly when a link links a declaration to it and a criterion does not use it, with these criteria. -/
theorem mem_unusedDeclarations {names : CriterionLink → List String} {signature : String → List String}
    {terms : List String} {links : List SpecLink} {criteria : List (Criterion × List String)} {t : String}
    {cs : List Criterion} :
    (t, cs) ∈ unusedDeclarations names signature terms links criteria ↔
      t ∈ terms ∧ (∃ d, .term ⟨t, d⟩ ∈ links) ∧ cs ≠ [] ∧ cs = unusingCriteria names signature links criteria t := by
  have some_iff : linkedDeclarations links t ≠ [] ↔ ∃ d, SpecLink.term ⟨t, d⟩ ∈ links := by
    simp [List.eq_nil_iff_forall_not_mem, mem_linkedDeclarations]
  simp only [unusedDeclarations, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h, hn, hc⟩, rfl, rfl⟩
    exact ⟨h, some_iff.mp hn, hc, rfl⟩
  · rintro ⟨h, hn, hc, rfl⟩
    exact ⟨t, ⟨h, some_iff.mpr hn, hc⟩, rfl, rfl⟩

/-! ## The criteria that are not implemented -/

/-- Only a criterion at `modelChecked` or `proved` has a claim. -/
theorem level_of_claimsOf {links : List SpecLink} {c : Criterion} (h : claimsOf links c ≠ []) :
    c.level = .modelChecked ∨ c.level = .proved := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
  rcases (mem_claimsOf.mp hl).2.2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inr h
  · exact .inl h

/--
A criterion lacks an implementation exactly when it is at `modelChecked` or `proved`
and has a claim, and no comment of the right form names after `follows` a declaration
that shows, for a link to the criterion, that it is implemented.
-/
theorem mem_missingImplementations {shows : CriterionLink → List String} {links : List SpecLink}
    {criteria : List Criterion} {comments : List (Comment Loc)} {c : Criterion} :
    c ∈ missingImplementations shows links criteria comments ↔
      c ∈ criteria ∧ (c.level = .modelChecked ∨ c.level = .proved) ∧ claimsOf links c ≠ [] ∧
        ∀ l, .criterion l ∈ links → l.criterion = (c.requirementId, c.name) → ∀ d ∈ shows l,
          ∀ x ∈ comments, ∀ ds, x.read = some (.ok (.follows ds)) → d ∉ ds := by
  simp only [missingImplementations, List.mem_filter, decide_eq_true_eq, mem_linksToCriteria, mem_followedBy,
    not_exists, not_and]
  exact ⟨fun ⟨hc, hn, h⟩ => ⟨hc, level_of_claimsOf hn, hn, h⟩, fun ⟨hc, _, hn, h⟩ => ⟨hc, hn, h⟩⟩

/-! ## Comments of a wrong form -/

/-- A comment of a wrong form follows nothing. -/
theorem followedBy_malformed {x : Comment Loc} {e : String} (h : x.read = some (.error e)) : followedBy x = [] := by
  simp [followedBy, h]

/-- A comment of a wrong form changes nothing in what lacks an implementation. -/
theorem missing_malformed {shows : CriterionLink → List String} {criteria : List Criterion} {links : List SpecLink}
    {comments : List (Comment Loc)} {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    missingImplementations shows links criteria (x :: comments) = missingImplementations shows links criteria comments ∧
      unfollowedDeclarations links (x :: comments) = unfollowedDeclarations links comments := by
  have all (d : String) : (∀ y ∈ x :: comments, d ∉ followedBy y) ↔ ∀ y ∈ comments, d ∉ followedBy y := by
    simp [followedBy_malformed h]
  simp only [missingImplementations, unfollowedDeclarations, all, and_self]

end MissingLinks

end

section
open FormalBases SpecLinks TraceComments MissingLinks

formalizes TRACE_007.missing_implementation
  as ∀ (Loc : Type) (shows : CriterionLink → List String) (links : List SpecLink) (criteria : List Criterion)
      (comments : List (Comment Loc)) (c : Criterion),
    c ∈ missingImplementations shows links criteria comments ↔
      c ∈ criteria ∧ (c.level = .modelChecked ∨ c.level = .proved) ∧ claimsOf links c ≠ [] ∧
        ∀ l, .criterion l ∈ links → l.criterion = (c.requirementId, c.name) → ∀ d ∈ shows l,
          ∀ x ∈ comments, ∀ ds, x.read = some (.ok (.follows ds)) → d ∉ ds
  with mem_missingImplementations
formalizes TRACE_007.unfollowed_declaration
  as ∀ (Loc : Type) (links : List SpecLink) (comments : List (Comment Loc)) (l : TermLink),
    l ∈ unfollowedDeclarations links comments ↔ .term l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, x.read = some (.ok (.follows ds)) → l.declaration ∉ ds
  with mem_unfollowedDeclarations
formalizes TRACE_007.unreferenced_term
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ (refs : List String) (t : Glossary.Term),
      t ∈ unreferencedTerms glossary refs ↔ t ∈ glossary ∧ ¬ Glossary.Refers glossary refs t.name
  with mem_unreferencedTerms
formalizes TRACE_007.several_declarations
  as ∀ (terms : List String) (links : List SpecLink) (t : String) (ds : List String),
    (t, ds) ∈ severalDeclarations terms links ↔
      t ∈ terms ∧ 1 < links.countP (fun | .term l => l.term = t | .criterion _ => false) ∧ ds = linkedDeclarations links t
  with mem_severalDeclarations
formalizes TRACE_007.several_declarations
  as ∀ (links : List SpecLink) (t d : String), d ∈ linkedDeclarations links t ↔ .term ⟨t, d⟩ ∈ links
  with mem_linkedDeclarations
formalizes TRACE_007.unrepresented_term
  as ∀ (terms : List String) (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String)
      (cs : List Criterion),
    (t, cs) ∈ unrepresentedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ d, .term ⟨t, d⟩ ∉ links) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t
  with mem_unrepresentedTerms
formalizes TRACE_007.unrepresented_term
  as ∀ (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ formalCriteria criteria t ↔
      (c.level = .modelChecked ∨ c.level = .proved) ∧ ∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs
  with mem_formalCriteria
formalizes TRACE_007.unused_declaration
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (terms : List String)
      (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String) (cs : List Criterion),
    (t, cs) ∈ unusedDeclarations names signature terms links criteria ↔
      t ∈ terms ∧ (∃ d, .term ⟨t, d⟩ ∈ links) ∧ cs ≠ [] ∧ cs = unusingCriteria names signature links criteria t
  with mem_unusedDeclarations
formalizes TRACE_007.unused_declaration
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (links : List SpecLink)
      (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ unusingCriteria names signature links criteria t ↔
      (∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs) ∧ claimsOf links c ≠ [] ∧
        ∀ l ∈ claimsOf links c, ∀ d, .term ⟨t, d⟩ ∈ links → uses names signature l d = false
  with mem_unusingCriteria
formalizes TRACE_007.unused_declaration
  as ∀ (links : List SpecLink) (c : Criterion) (l : CriterionLink),
    l ∈ claimsOf links c ↔ .criterion l ∈ links ∧ l.criterion = (c.requirementId, c.name) ∧
      ((c.level = .proved ∧ ((∃ s, l.linked = .theorem s ∨ l.linked = .modelTheorem s) ∨
          ∃ t : LinkedTemporalProperty, t.1 = l)) ∨
        (c.level = .modelChecked ∧ ∃ p : LinkedProperty, p.1 = l))
  with mem_claimsOf
formalizes TRACE_007.unused_declaration
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (l : CriterionLink) (d : String),
    uses names signature l d = true ↔ d ∈ names l ∨ ∃ n ∈ names l, d ∈ signature n
  with uses_iff

end
