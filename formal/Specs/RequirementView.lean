module

public import Kukw.TraceLink
public import Requirements.View
public import Specs.Glossary
public import Specs.TraceComments

/-!
# Spec: what `kukw show-requirements` shows

Which requirements `kukw show-requirements` shows, in which order, which links
and which terms it shows for each requirement and each criterion, and which
links it shows for each term, as Lean functions on the IDs of the requirements, the links of the specs, the comments
of the implementation and the tests, and the glossary. It formalizes `VIEW_001`. The tests of the
implementation check the claim of each theorem with representative values.

A comment is a comment of `TraceComments`, as `TRACE_004` reads it, and which
criteria a comment names after `tests` is `TraceComments.testedBy`, as for
`kukw check-links`. The glossary is a glossary of `Glossary`, whose terms were
declared one after another, the latest first. Which files and lines are read,
how the formal base is read, that the references of a requirement are those of
every slot of each of its criteria, to which criteria a property of a Veil model is
linked inside its model (the criteria `properties` of `missing`, which
`CriterionLinks.Linked.property` tells for each link), the text of the output, its
colors and the exit status are at the boundary of the spec.

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `VIEW_001`.
-/

public section

namespace RequirementView

open TraceComments

/-! ## Which requirements are shown -/

/-- Each element of `l` once, at the place where it first appears. -/
@[expose] def firstOccurrences : List String → List String
  | [] => []
  | x :: xs => x :: (firstOccurrences xs).filter (· ≠ x)

/--
The requirements that are shown for the IDs `args`, among the IDs `known` of
the declared and withdrawn requirements: each given ID once, in the order in
which it is first given, or, when an ID is not known, the IDs that are not
known, which are reported instead.
-/
@[expose] def selectGiven (known args : List String) : Except (List String) (List String) :=
  match args.filter (fun x => x ∉ known) with
  | [] => .ok (firstOccurrences args)
  | unknown => .error (firstOccurrences unknown)

/-- An ID of a requirement: the prefix of its area and its number. -/
structure Id where
  area : RequirementIdText.AreaPrefix
  number : Nat
  deriving DecidableEq

/-- Whether the ID `a` comes before `b`, or is `b`: by the prefix of the area, then by the number. -/
@[expose] def Id.le (a b : Id) : Bool :=
  decide (a.area < b.area) || (decide (a.area = b.area) && decide (a.number ≤ b.number))

/-- The requirements that `--all` shows, among the IDs `ids` of the declared and withdrawn requirements: all of them, in the order of `Id.le`. -/
@[expose] def selectAll (ids : List Id) : List Id :=
  ids.mergeSort Id.le

/-! ## Which links are shown -/

/-- A link of a spec with `formalizes`: the criterion, as the ID of its requirement and its name, and the declaration. -/
structure SpecLink where
  criterion : String × String
  declaration : String

/-- A link of a spec with `formalizes` to a term: the reference name of the term, and the declaration. -/
structure TermLink where
  term : String
  declaration : String

variable {Loc : Type}

/-- The declarations that are shown for the term `t`: those that a link among `links` links to it, in the order of the links. -/
@[expose] def termLinks (links : List TermLink) (t : String) : List String :=
  (links.filter (·.term = t)).map (·.declaration)

/-- The declarations that are shown for the criterion `c`: those that a link among `links` links to it, in the order of the links. -/
@[expose] def specLinks (links : List SpecLink) (c : String × String) : List String :=
  (links.filter (·.criterion = c)).map (·.declaration)

/-- The comments that are shown for the criterion `c`, with their locations and the names after `checks`: the well-formed `tests` comments among `comments` that name it, in their order. -/
@[expose] def testComments (comments : List (Comment Loc)) (c : String × String) : List (Loc × List String) :=
  comments.filterMap fun x =>
    match x.read with
    | some (.ok (.tests crs ds)) => if c ∈ crs then some (x.loc, ds) else none
    | _ => none

/-- The comments that are shown for the requirement `id`, with their locations and the names after `follows`: the well-formed `implements` comments among `comments` that name it, in their order. -/
@[expose] def implementationComments (comments : List (Comment Loc)) (id : String) :
    List (Loc × List String) :=
  comments.filterMap fun x =>
    match x.read with
    | some (.ok (.implements rs ds)) => if id ∈ rs then some (x.loc, ds) else none
    | _ => none

/--
The criteria among `criteria` that are shown as missing a link: those at
`proved` that no spec links to, among the criteria `linked` that the specs link
to, those at `modelChecked` to which no property of a Veil model is linked
inside its model, among the criteria `properties` to which one is, and those at
`tested` that no well-formed `tests` comment among `comments` names.
-/
@[expose] def missing (criteria : List Criterion) (linked properties : List (String × String))
    (comments : List (Comment Loc)) : List Criterion :=
  criteria.filter fun c =>
    (c.level = .proved ∧ (c.requirementId, c.name) ∉ linked) ∨
      (c.level = .modelChecked ∧ (c.requirementId, c.name) ∉ properties) ∨
      (c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x)

/-! ## Which terms are shown -/

/--
The terms among `glossary`, whose latest term is first, that `refs` refer to,
directly or through the definitions of other terms, in the order of the
glossary. A term refers only to terms that are declared before it, so one pass
finds them all.
-/
@[expose] def shownTerms : List Glossary.Term → List String → List Glossary.Term
  | [], _ => []
  | t :: earlier, refs =>
    if t.name ∈ refs then t :: shownTerms earlier (refs ++ t.refs) else shownTerms earlier refs

/-- Whether `refs` refer to the term with the reference name `r`, directly or through the definitions of terms of `glossary`. -/
inductive Refers (glossary : List Glossary.Term) (refs : List String) : String → Prop
  | direct {r : String} : r ∈ refs → Refers glossary refs r
  | through {t : Glossary.Term} {r : String} :
      Refers glossary refs t.name → t ∈ glossary → r ∈ t.refs → Refers glossary refs r

/-! ## Which requirements are shown -/

/-- An element appears among the first occurrences exactly when it appears in the list. -/
theorem mem_firstOccurrences {l : List String} {x : String} : x ∈ firstOccurrences l ↔ x ∈ l := by
  induction l with
  | nil => simp [firstOccurrences]
  | cons y ys ih =>
    simp only [firstOccurrences, List.mem_cons, List.mem_filter, ih, decide_eq_true_eq]
    by_cases h : x = y <;> simp [h]

/-- No element appears twice among the first occurrences. -/
theorem nodup_firstOccurrences (l : List String) : (firstOccurrences l).Nodup := by
  induction l with
  | nil => simp [firstOccurrences]
  | cons y ys ih =>
    simp only [firstOccurrences, List.nodup_cons, List.mem_filter, decide_eq_true_eq]
    exact ⟨by simp, ih.filter _⟩

/-- The first occurrences keep the order in which the elements first appear in the list. -/
theorem pairwise_firstOccurrences (l : List String) :
    (firstOccurrences l).Pairwise fun a b => l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp [firstOccurrences]
  | cons y ys ih =>
    simp only [firstOccurrences, List.pairwise_cons, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun b ⟨_, hb⟩ => ?_, ?_⟩
    · simp [List.idxOf_cons, Ne.symm hb]
    · refine (ih.sublist List.filter_sublist).imp_of_mem fun {a b} ha hb h => ?_
      rw [List.mem_filter, decide_eq_true_eq] at ha hb
      simp [List.idxOf_cons, Ne.symm ha.2, Ne.symm hb.2, h]

/-- Given IDs that are all known, the requirements with those IDs are shown, each once, in the order in which they are first given; otherwise none is shown. -/
theorem selectGiven_eq_ok {known args shown : List String} :
    selectGiven known args = .ok shown ↔ (∀ x ∈ args, x ∈ known) ∧ shown = firstOccurrences args := by
  unfold selectGiven
  split
  · rename_i h
    rw [List.filter_eq_nil_iff] at h
    simp only [Except.ok.injEq]
    exact ⟨fun h' => ⟨fun x hx => by simpa using h x hx, h'.symm⟩, fun ⟨_, h'⟩ => h'.symm⟩
  · rename_i _ h
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    exact absurd (List.filter_eq_nil_iff.mpr fun x hx => by simpa using hall x hx) h

/-- Given an ID that is not known, the IDs that are not known are reported, each once, and nothing is shown. -/
theorem selectGiven_eq_error {known args unknown : List String} :
    selectGiven known args = .error unknown ↔
      (∃ x ∈ args, x ∉ known) ∧ unknown = firstOccurrences (args.filter fun x => x ∉ known) := by
  unfold selectGiven
  split
  · rename_i h
    rw [List.filter_eq_nil_iff] at h
    simp only [reduceCtorEq, false_iff, not_and]
    rintro ⟨x, hx, hk⟩
    exact absurd hk (by simpa using h x hx)
  · rename_i l h
    simp only [Except.error.injEq]
    constructor
    · rintro rfl
      refine ⟨?_, rfl⟩
      cases hl : args.filter (fun x => x ∉ known) with
      | nil => exact absurd hl h
      | cons x _ =>
        have : x ∈ args.filter (fun x => x ∉ known) := by rw [hl]; exact List.mem_cons_self
        exact ⟨x, by simpa using this⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- The order of IDs is transitive. -/
theorem Id.le_trans (a b c : Id) : Id.le a b → Id.le b c → Id.le a c := by
  simp only [Id.le, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  rintro (hab | ⟨hab, hab'⟩) (hbc | ⟨hbc, hbc'⟩)
  · exact .inl (String.lt_trans hab hbc)
  · exact .inl (hbc ▸ hab)
  · exact .inl (hab ▸ hbc)
  · exact .inr ⟨hab.trans hbc, Nat.le_trans hab' hbc'⟩

/-- Any two IDs are ordered, one way or the other. -/
theorem Id.le_total (a b : Id) : Id.le a b || Id.le b a := by
  simp only [Id.le, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]
  by_cases hab : a.area < b.area
  · exact .inl (.inl hab)
  by_cases hba : b.area < a.area
  · exact .inr (.inl hba)
  have h : a.area = b.area := String.le_antisymm (String.not_lt.mp hba) (String.not_lt.mp hab)
  rcases Nat.le_total a.number b.number with h' | h'
  · exact .inl (.inr ⟨h, h'⟩)
  · exact .inr (.inr ⟨h.symm, h'⟩)

/-- With `--all`, every declared and withdrawn requirement is shown once for each time its ID is known. -/
theorem selectAll_perm (ids : List Id) : (selectAll ids).Perm ids :=
  List.mergeSort_perm ids _

/-- With `--all`, the requirements are shown in the order of their IDs: by the prefix of their area, then by their number. -/
theorem selectAll_pairwise (ids : List Id) :
    (selectAll ids).Pairwise fun a b =>
      a.area < b.area ∨ (a.area = b.area ∧ a.number ≤ b.number) := by
  have := List.pairwise_mergeSort (le := Id.le) Id.le_trans Id.le_total ids
  exact this.imp fun h => by simpa [Id.le] using h

/-! ## Which links are shown -/

/-- The declarations shown for a criterion are exactly those that a spec links to it. -/
theorem mem_specLinks {links : List SpecLink} {c : String × String} {d : String} :
    d ∈ specLinks links c ↔ ∃ l ∈ links, l.criterion = c ∧ l.declaration = d := by
  simp [specLinks, and_assoc]

/-- The declarations shown for a term are exactly those that a spec links to it. -/
theorem mem_termLinks {links : List TermLink} {t d : String} :
    d ∈ termLinks links t ↔ ∃ l ∈ links, l.term = t ∧ l.declaration = d := by
  simp [termLinks, and_assoc]

/-- The comments shown for a criterion are exactly the well-formed `tests` comments that name it, with the names after `checks`. -/
theorem mem_testComments {comments : List (Comment Loc)} {c : String × String} {p : Loc × List String} :
    p ∈ testComments comments c ↔
      ∃ x ∈ comments, ∃ crs ds, x.read = some (.ok (.tests crs ds)) ∧ c ∈ crs ∧ p = (x.loc, ds) := by
  simp only [testComments, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    split at h
    · rename_i crs ds hr
      split at h
      · exact ⟨x, hx, crs, ds, hr, by assumption, (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · rintro ⟨x, hx, crs, ds, hr, hc, rfl⟩
    exact ⟨x, hx, by simp [hr, hc]⟩

/-- The comments shown for a requirement are exactly the well-formed `implements` comments that name it, with the names after `follows`. -/
theorem mem_implementationComments {comments : List (Comment Loc)} {id : String} {p : Loc × List String} :
    p ∈ implementationComments comments id ↔
      ∃ x ∈ comments, ∃ rs ds, x.read = some (.ok (.implements rs ds)) ∧ id ∈ rs ∧ p = (x.loc, ds) := by
  simp only [implementationComments, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    split at h
    · rename_i rs ds hr
      split at h
      · exact ⟨x, hx, rs, ds, hr, by assumption, (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · rintro ⟨x, hx, rs, ds, hr, hi, rfl⟩
    exact ⟨x, hx, by simp [hr, hi]⟩

/--
A criterion is shown as missing a link exactly when it is at `proved` and no
spec links to it, at `modelChecked` and no property of a Veil model is linked
to it inside its model, or at `tested` and no well-formed `tests` comment names
it.
-/
theorem mem_missing {criteria : List Criterion} {linked properties : List (String × String)}
    {comments : List (Comment Loc)} {c : Criterion} :
    c ∈ missing criteria linked properties comments ↔ c ∈ criteria ∧
      ((c.level = .proved ∧ (c.requirementId, c.name) ∉ linked) ∨
        (c.level = .modelChecked ∧ (c.requirementId, c.name) ∉ properties) ∨
        (c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x)) := by
  simp [missing]

/-- A criterion at `tested` is shown as missing a test exactly when `kukw check-links` reports it as missing a test. -/
theorem mem_missing_of_tested {fb : FormalBase} {linked properties : List (String × String)}
    {comments : List (Comment Loc)} {c : Criterion} (h : c.level = .tested) :
    c ∈ missing fb.criteria linked properties comments ↔ c ∈ missingTests fb comments := by
  simp [missing, missingTests, h]

/-- A comment of a wrong form changes none of the comments that are shown for a criterion. -/
theorem testComments_malformed {comments : List (Comment Loc)} {x : Comment Loc} {e : String}
    (h : x.read = some (.error e)) (c : String × String) :
    testComments (x :: comments) c = testComments comments c := by
  simp [testComments, h]

/-- A comment of a wrong form changes none of the comments that are shown for a requirement. -/
theorem implementationComments_malformed {comments : List (Comment Loc)} {x : Comment Loc} {e : String}
    (h : x.read = some (.error e)) (id : String) :
    implementationComments (x :: comments) id = implementationComments comments id := by
  simp [implementationComments, h]

/-- A comment of a wrong form changes none of the criteria that are shown as missing a link. -/
theorem missing_malformed {criteria : List Criterion} {linked properties : List (String × String)}
    {comments : List (Comment Loc)} {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    missing criteria linked properties (x :: comments) = missing criteria linked properties comments := by
  unfold missing
  congr 1
  funext c
  apply decide_eq_decide.mpr
  simp [testedBy, h]

/-! ## Which terms are shown -/

/-- The terms that are shown are terms of the glossary, in its order. -/
theorem shownTerms_sublist (glossary : List Glossary.Term) (refs : List String) :
    (shownTerms glossary refs).Sublist glossary := by
  induction glossary generalizing refs with
  | nil => simp [shownTerms]
  | cons t earlier ih =>
    simp only [shownTerms]
    split
    · exact (ih _).cons_cons t
    · exact (ih _).cons t

/-- Each term is shown once. -/
theorem shownTerms_nodup {ic : TraceCommentText.IdentChars} {glossary : List Glossary.Term}
    (h : Glossary.Declared ic glossary) (refs : List String) :
    ((shownTerms glossary refs).map (·.name)).Nodup :=
  (Glossary.nodup_names h).sublist ((shownTerms_sublist glossary refs).map _)

/-- More references refer to more terms, and more terms carry more references. -/
theorem Refers.mono {g g' : List Glossary.Term} {refs refs' : List String} {r : String}
    (hg : ∀ t ∈ g, t ∈ g') (hr : ∀ r ∈ refs, Refers g' refs' r) (h : Refers g refs r) :
    Refers g' refs' r := by
  induction h with
  | direct h => exact hr _ h
  | through _ ht hrt ih => exact .through ih (hg _ ht) hrt

/-- The latest term is referred to only directly, because no earlier term refers to it. -/
theorem refers_latest {t : Glossary.Term} {earlier : List Glossary.Term} {refs : List String}
    (hn : t.name ∉ Glossary.names earlier) (ht : ∀ r ∈ t.refs, r ∈ Glossary.names earlier)
    (he : ∀ s ∈ earlier, ∀ r ∈ s.refs, r ∈ Glossary.names earlier) :
    Refers (t :: earlier) refs t.name ↔ t.name ∈ refs := by
  refine ⟨fun h => ?_, .direct⟩
  generalize hx : t.name = x at h
  cases h with
  | direct h => exact h
  | through _ hs hr =>
    subst hx
    rcases List.mem_cons.mp hs with rfl | hs
    · exact absurd (ht _ hr) hn
    · exact absurd (he _ hs _ hr) hn

/-- What is referred to in a glossary, apart from its latest term, is referred to in the earlier glossary, with the references of the latest term when it is referred to. -/
theorem refers_earlier {t : Glossary.Term} {earlier : List Glossary.Term} {refs : List String}
    (hn : t.name ∉ Glossary.names earlier) (ht : ∀ r ∈ t.refs, r ∈ Glossary.names earlier)
    (he : ∀ s ∈ earlier, ∀ r ∈ s.refs, r ∈ Glossary.names earlier) {r : String} :
    Refers (t :: earlier) refs r ↔
      Refers earlier (if t.name ∈ refs then refs ++ t.refs else refs) r := by
  have latest := refers_latest (refs := refs) hn ht he
  constructor
  · intro h
    induction h with
    | direct h => exact .direct (by split <;> simp [h])
    | @through s r hs hmem hr ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .direct (by simp [latest.mp hs, hr])
      · exact .through ih hmem hr
  · refine Refers.mono (fun _ => List.mem_cons_of_mem _) fun r hr => ?_
    split at hr
    · rename_i hin
      rcases List.mem_append.mp hr with hr | hr
      · exact .direct hr
      · exact .through (.direct hin) List.mem_cons_self hr
    · exact .direct hr

/-- The terms that are shown are exactly those that the references refer to, directly or through definitions. -/
theorem mem_shownTerms {ic : TraceCommentText.IdentChars} {glossary : List Glossary.Term}
    (h : Glossary.Declared ic glossary) {refs : List String} {t : Glossary.Term} :
    t ∈ shownTerms glossary refs ↔ t ∈ glossary ∧ Refers glossary refs t.name := by
  induction h generalizing refs t with
  | empty => simp [shownTerms]
  | @declare _ earlier _ s hd' hd ih =>
    obtain ⟨rfl, hn, hs⟩ := Glossary.eq_of_declare hd
    have he := Glossary.refs_declared hd'
    have latest := refers_latest (refs := refs) hn hs he
    have rest := @refers_earlier s earlier refs hn hs he
    simp only [shownTerms]
    by_cases hin : s.name ∈ refs
    · simp only [hin, ite_true] at rest ⊢
      rw [List.mem_cons, ih, List.mem_cons, rest]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, rest.mp (latest.mpr hin)⟩
        · exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · exact .inr ⟨h1, h2⟩
    · simp only [hin, ite_false] at rest ⊢
      rw [ih, List.mem_cons, rest]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd (latest.mp (rest.mpr h2)) hin
        · exact ⟨h1, h2⟩

end RequirementView

end

section
open RequirementView TraceComments

formalizes spec_link with SpecLink, TermLink

formalizes VIEW_001.given_requirements
  as ∀ (known args shown : List String),
    selectGiven known args = .ok shown ↔ (∀ x ∈ args, x ∈ known) ∧ shown = firstOccurrences args
  with selectGiven_eq_ok
formalizes VIEW_001.given_requirements
  as ∀ (l : List String) (x : String), x ∈ firstOccurrences l ↔ x ∈ l
  with mem_firstOccurrences
formalizes VIEW_001.given_requirements
  as ∀ (l : List String), (firstOccurrences l).Nodup
  with nodup_firstOccurrences
formalizes VIEW_001.given_requirements
  as ∀ (l : List String), (firstOccurrences l).Pairwise fun a b => l.idxOf a < l.idxOf b
  with pairwise_firstOccurrences
formalizes VIEW_001.all_requirements
  as ∀ (ids : List Id), (selectAll ids).Perm ids
  with selectAll_perm
formalizes VIEW_001.all_requirements
  as ∀ (ids : List Id), (selectAll ids).Pairwise fun a b =>
    a.area < b.area ∨ (a.area = b.area ∧ a.number ≤ b.number)
  with selectAll_pairwise
formalizes VIEW_001.term_links
  as ∀ (links : List TermLink) (t d : String),
    d ∈ termLinks links t ↔ ∃ l ∈ links, l.term = t ∧ l.declaration = d
  with mem_termLinks
formalizes VIEW_001.spec_links
  as ∀ (links : List SpecLink) (c : String × String) (d : String),
    d ∈ specLinks links c ↔ ∃ l ∈ links, l.criterion = c ∧ l.declaration = d
  with mem_specLinks
formalizes VIEW_001.test_links
  as ∀ (Loc : Type) (comments : List (Comment Loc)) (c : String × String) (p : Loc × List String),
    p ∈ testComments comments c ↔
      ∃ x ∈ comments, ∃ crs ds, x.read = some (.ok (.tests crs ds)) ∧ c ∈ crs ∧ p = (x.loc, ds)
  with mem_testComments
formalizes VIEW_001.implementation_links
  as ∀ (Loc : Type) (comments : List (Comment Loc)) (id : String) (p : Loc × List String),
    p ∈ implementationComments comments id ↔
      ∃ x ∈ comments, ∃ rs ds, x.read = some (.ok (.implements rs ds)) ∧ id ∈ rs ∧ p = (x.loc, ds)
  with mem_implementationComments
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (criteria : List Criterion) (linked properties : List (String × String))
      (comments : List (Comment Loc)) (c : Criterion),
    c ∈ missing criteria linked properties comments ↔ c ∈ criteria ∧
      ((c.level = .proved ∧ (c.requirementId, c.name) ∉ linked) ∨
        (c.level = .modelChecked ∧ (c.requirementId, c.name) ∉ properties) ∨
        (c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x))
  with mem_missing
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (fb : FormalBase) (linked properties : List (String × String))
      (comments : List (Comment Loc)) (c : Criterion),
    c.level = .tested → (c ∈ missing fb.criteria linked properties comments ↔ c ∈ missingTests fb comments)
  with mem_missing_of_tested
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) → ∀ (c : String × String),
      testComments (x :: comments) c = testComments comments c
  with testComments_malformed
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) → ∀ (id : String),
      implementationComments (x :: comments) id = implementationComments comments id
  with implementationComments_malformed
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (criteria : List Criterion) (linked properties : List (String × String))
      (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) →
      missing criteria linked properties (x :: comments) = missing criteria linked properties comments
  with missing_malformed
formalizes VIEW_001.terms_shown
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ (refs : List String) (t : Glossary.Term),
      t ∈ shownTerms glossary refs ↔ t ∈ glossary ∧ Refers glossary refs t.name
  with mem_shownTerms
formalizes VIEW_001.terms_shown
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ refs : List String, ((shownTerms glossary refs).map (·.name)).Nodup
  with shownTerms_nodup

end
