module

public import Kukw.TraceLink
public import Requirements.View
public import Specs.Glossary
public import Specs.LinkRanges
public import Specs.MissingLinks
public import Specs.SpecLinks
public import Specs.TraceComments

/-!
# Spec: what `kukw show-requirements` shows

Which requirements `kukw show-requirements` shows, in which order, which links
and which terms it shows for each requirement and each criterion, and which
links it shows for each term, as Lean functions on the IDs of the requirements,
the links of the specs, the comments of the implementation and the tests, and
the glossary. It formalizes `VIEW_001`. The tests of the implementation check
the claim of each theorem with representative values.

A comment is a comment of `TraceComments`, as `TRACE_004` reads it, and which
criteria a comment names after `tests` is `TraceComments.testedBy`, as for
`kukw check-links`. The place of a comment is its file and its range, as
`LinkRanges` finds it. What lacks an implementation is found by the functions of
`MissingLinks`, for the criteria, the terms and the links that are shown. The
glossary is a glossary of `Glossary`, whose terms were declared one after
another, the latest first.

At the boundary of the spec are:

- what is read: the arguments (`VIEW_001.accepts_arguments`,
  `VIEW_001.rejects_other_arguments`), the files and their lines
  (`VIEW_001.reads_comments`), the formal base (`VIEW_001.run_at_root`), that the
  references of a requirement are those of every slot of each of its criteria
  (`REQ_007.readable`), and what a link links, as in `SpecLinks`;
- the text of the output (`VIEW_001.summary`, `VIEW_001.criterion_shown`,
  `VIEW_001.pattern_sentence`, `VIEW_001.term_shown`, `VIEW_001.links_shown`,
  `VIEW_001.formal_definitions`, `VIEW_001.withdrawn`, `VIEW_001.not_wrapped`), its
  colors (`VIEW_001.term_color`, `VIEW_001.colors_on_terminal`,
  `VIEW_001.no_colors_elsewhere`, `VIEW_001.no_color_variable`,
  `VIEW_001.color_option`, `VIEW_001.no_color_option`), the error for an ID that is not
  declared (`VIEW_001.undeclared_id`) and the exit status (`VIEW_001.exit_status`).

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `VIEW_001`.
-/

public section

namespace RequirementView

open FormalBases SpecLinks TraceComments
open LinkRanges (Line Range range)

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
  decide (a.area.1 < b.area.1) || (decide (a.area = b.area) && decide (a.number ≤ b.number))

/-- The requirements that `--all` shows, among the IDs `ids` of the declared and withdrawn requirements: all of them, in the order of `Id.le`. -/
@[expose] def selectAll (ids : List Id) : List Id :=
  ids.mergeSort Id.le

/-! ## Which links are shown -/

variable {Loc : Type}

/-- The declarations that are shown for the term `t`: those that a link among `links` links to it, in the order of the links. -/
@[expose] def termLinks (links : List SpecLink) (t : String) : List String :=
  links.filterMap fun
    | .term l => if l.term = t then some l.declaration else none
    | .criterion _ => none

/-- The declarations that are shown for the criterion `c`: those that a link among `links` links to it, in the order of the links. -/
@[expose] def specLinks (links : List SpecLink) (c : String × String) : List String :=
  links.filterMap fun
    | .criterion l => if l.criterion = c then some l.declaration else none
    | .term _ => none

/-- The comments that are shown for the criterion `c`, with their locations and the names after `checks`: the well-formed `tests` comments among `comments` that name it, in their order. -/
@[expose] def testComments (comments : List (Comment Loc)) (c : String × String) : List (Loc × List String) :=
  comments.filterMap fun x =>
    match x.read with
    | some (.ok (.tests crs ds)) => if c ∈ crs then some (x.loc, ds) else none
    | _ => none

/-- The comments that are shown for the criterion `c`, with their locations and the names after `follows`: the well-formed `implements` comments among `comments` that name it, in their order. -/
@[expose] def implementationComments (comments : List (Comment Loc)) (c : String × String) :
    List (Loc × List String) :=
  comments.filterMap fun x =>
    match x.read with
    | some (.ok (.implements crs ds)) => if c ∈ crs then some (x.loc, ds) else none
    | _ => none

/-- The comments that are shown for the term `t`, with their locations and the names after `follows`: the well-formed `implements` comments among `comments` that name it, in their order. -/
@[expose] def termComments (comments : List (Comment Loc)) (t : String) : List (Loc × List String) :=
  comments.filterMap fun x =>
    match x.read with
    | some (.ok (.implementsTerms ts ds)) => if t ∈ ts then some (x.loc, ds) else none
    | _ => none

/--
The criteria among `criteria` that are shown as missing the link that their
level asks for: those at
`proved` that none of the links `links` of the specs links to, those at
`modelChecked` to which none links a property of a Veil model inside its model, and those at
`tested` that no well-formed `tests` comment among `comments` names.
-/
@[expose] def missing (criteria : List Criterion) (links : List SpecLink)
    (comments : List (Comment Loc)) : List Criterion :=
  criteria.filter fun c =>
    (c.level = .proved ∧ ∀ l ∈ linksToCriteria links, l.criterion ≠ (c.requirementId, c.name)) ∨
      (c.level = .modelChecked ∧ ∀ l ∈ linksToCriteria links, l.criterion = (c.requirementId, c.name) → l.linked ≠ .property) ∨
      (c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x)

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
  by_cases hab : a.area.1 < b.area.1
  · exact .inl (.inl hab)
  by_cases hba : b.area.1 < a.area.1
  · exact .inr (.inl hba)
  have h : a.area = b.area := Subtype.ext <| String.le_antisymm (String.not_lt.mp hba) (String.not_lt.mp hab)
  rcases Nat.le_total a.number b.number with h' | h'
  · exact .inl (.inr ⟨h, h'⟩)
  · exact .inr (.inr ⟨h.symm, h'⟩)

/-- With `--all`, every declared and withdrawn requirement is shown once for each time its ID is known. -/
theorem selectAll_perm (ids : List Id) : (selectAll ids).Perm ids :=
  List.mergeSort_perm ids _

/-- With `--all`, the requirements are shown in the order of their IDs: by the prefix of their area, then by their number. -/
theorem selectAll_pairwise (ids : List Id) :
    (selectAll ids).Pairwise fun a b =>
      a.area.1 < b.area.1 ∨ (a.area = b.area ∧ a.number ≤ b.number) := by
  have := List.pairwise_mergeSort (le := Id.le) Id.le_trans Id.le_total ids
  exact this.imp fun h => by simpa [Id.le] using h

/-! ## Which links are shown -/

/-- The declarations shown for a criterion are exactly those that a spec links to it. -/
theorem mem_specLinks {links : List SpecLink} {c : String × String} {d : String} :
    d ∈ specLinks links c ↔ ∃ k, .criterion ⟨c, d, k⟩ ∈ links := by
  simp only [specLinks, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, h⟩
    split at h
    · split at h
      · rename_i l' hc
        obtain ⟨c', d', k⟩ := l'
        cases hc
        cases h
        exact ⟨k, hl⟩
      · cases h
    · cases h
  · rintro ⟨k, h⟩
    exact ⟨_, h, by simp⟩

/-- The declarations shown for a term are exactly those that a spec links to it. -/
theorem mem_termLinks {links : List SpecLink} {t d : String} :
    d ∈ termLinks links t ↔ .term ⟨t, d⟩ ∈ links := by
  simp only [termLinks, List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, h⟩
    split at h
    · split at h
      · rename_i l' ht
        obtain ⟨t', d'⟩ := l'
        cases ht
        cases h
        exact hl
      · cases h
    · cases h
  · intro h
    exact ⟨_, h, by simp⟩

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

/-- The comments shown for a criterion as its implementation are exactly the well-formed `implements` comments that name it, with the names after `follows`. -/
theorem mem_implementationComments {comments : List (Comment Loc)} {c : String × String} {p : Loc × List String} :
    p ∈ implementationComments comments c ↔
      ∃ x ∈ comments, ∃ crs ds, x.read = some (.ok (.implements crs ds)) ∧ c ∈ crs ∧ p = (x.loc, ds) := by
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

/-- The comments shown for a term are exactly the well-formed `implements` comments that name it, with the names after `follows`. -/
theorem mem_termComments {comments : List (Comment Loc)} {t : String} {p : Loc × List String} :
    p ∈ termComments comments t ↔
      ∃ x ∈ comments, ∃ ts ds, x.read = some (.ok (.implementsTerms ts ds)) ∧ t ∈ ts ∧ p = (x.loc, ds) := by
  simp only [termComments, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    split at h
    · rename_i ts ds hr
      split at h
      · exact ⟨x, hx, ts, ds, hr, by assumption, (Option.some.inj h).symm⟩
      · simp at h
    · simp at h
  · rintro ⟨x, hx, ts, ds, hr, ht, rfl⟩
    exact ⟨x, hx, by simp [hr, ht]⟩

/-- The comments of the files `files` that are shown for a criterion are exactly the well-formed `tests` comments that name it, each with its file and its range, and with the names after `checks`. -/
theorem testComments_ranges {files : List (String × List Line)} {c : String × String} {p : (String × Range) × List String} :
    p ∈ testComments (files.flatMap fun f => LinkRanges.comments f.1 f.2) c ↔
      ∃ f ∈ files, ∃ i n crs ds, f.2[i]? = some (.comment n (.ok (.tests crs ds))) ∧ c ∈ crs ∧
        p = ((f.1, range f.2 i), ds) := by
  simp only [mem_testComments, List.mem_flatMap, LinkRanges.mem_comments]
  constructor
  · rintro ⟨_, ⟨f, hf, i, n, r, h, rfl⟩, xs, ds, hr, hx, rfl⟩
    cases hr
    exact ⟨f, hf, i, n, xs, ds, h, hx, rfl⟩
  · rintro ⟨f, hf, i, n, xs, ds, h, hx, rfl⟩
    exact ⟨_, ⟨f, hf, i, n, _, h, rfl⟩, xs, ds, rfl, hx, rfl⟩

/-- The comments of the files `files` that are shown for a criterion as its implementation are exactly the well-formed `implements` comments that name it, each with its file and its range, and with the names after `follows`. -/
theorem implementationComments_ranges {files : List (String × List Line)} {c : String × String} {p : (String × Range) × List String} :
    p ∈ implementationComments (files.flatMap fun f => LinkRanges.comments f.1 f.2) c ↔
      ∃ f ∈ files, ∃ i n crs ds, f.2[i]? = some (.comment n (.ok (.implements crs ds))) ∧ c ∈ crs ∧
        p = ((f.1, range f.2 i), ds) := by
  simp only [mem_implementationComments, List.mem_flatMap, LinkRanges.mem_comments]
  constructor
  · rintro ⟨_, ⟨f, hf, i, n, r, h, rfl⟩, xs, ds, hr, hx, rfl⟩
    cases hr
    exact ⟨f, hf, i, n, xs, ds, h, hx, rfl⟩
  · rintro ⟨f, hf, i, n, xs, ds, h, hx, rfl⟩
    exact ⟨_, ⟨f, hf, i, n, _, h, rfl⟩, xs, ds, rfl, hx, rfl⟩

/-- The comments of the files `files` that are shown for a term are exactly the well-formed `implements` comments that name it, each with its file and its range, and with the names after `follows`. -/
theorem termComments_ranges {files : List (String × List Line)} {t : String} {p : (String × Range) × List String} :
    p ∈ termComments (files.flatMap fun f => LinkRanges.comments f.1 f.2) t ↔
      ∃ f ∈ files, ∃ i n ts ds, f.2[i]? = some (.comment n (.ok (.implementsTerms ts ds))) ∧ t ∈ ts ∧
        p = ((f.1, range f.2 i), ds) := by
  simp only [mem_termComments, List.mem_flatMap, LinkRanges.mem_comments]
  constructor
  · rintro ⟨_, ⟨f, hf, i, n, r, h, rfl⟩, xs, ds, hr, hx, rfl⟩
    cases hr
    exact ⟨f, hf, i, n, xs, ds, h, hx, rfl⟩
  · rintro ⟨f, hf, i, n, xs, ds, h, hx, rfl⟩
    exact ⟨_, ⟨f, hf, i, n, _, h, rfl⟩, xs, ds, rfl, hx, rfl⟩

/--
A criterion is shown as missing the link that its level asks for exactly when it is at `proved` and no
spec links to it, at `modelChecked` and no property of a Veil model is linked
to it inside its model, or at `tested` and no well-formed `tests` comment names
it.
-/
theorem mem_missing {criteria : List Criterion} {links : List SpecLink}
    {comments : List (Comment Loc)} {c : Criterion} :
    c ∈ missing criteria links comments ↔ c ∈ criteria ∧
      ((c.level = .proved ∧ ∀ l, .criterion l ∈ links → l.criterion ≠ (c.requirementId, c.name)) ∨
        (c.level = .modelChecked ∧
          ¬ ∃ p : LinkedProperty, .criterion p.1 ∈ links ∧ p.1.criterion = (c.requirementId, c.name)) ∨
        (c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x)) := by
  have property_iff : (∀ l, .criterion l ∈ links → l.criterion = (c.requirementId, c.name) → l.linked ≠ .property) ↔
      ¬ ∃ p : LinkedProperty, .criterion p.1 ∈ links ∧ p.1.criterion = (c.requirementId, c.name) :=
    ⟨fun h ⟨p, hm, he⟩ => h p.1 hm he p.2, fun h l hm he hp => h ⟨⟨l, hp⟩, hm, he⟩⟩
  simp only [missing, List.mem_filter, decide_eq_true_eq, mem_linksToCriteria, property_iff]

/-- A criterion at `tested` is shown as missing a test exactly when `kukw check-links` reports it as missing a test. -/
theorem mem_missing_of_tested {fb : FormalBase} {links : List SpecLink}
    {comments : List (Comment Loc)} {c : Criterion} (h : c.level = .tested) :
    c ∈ missing fb.criteria links comments ↔ c ∈ missingTests fb comments := by
  simp [missing, missingTests, h]

/-- A comment of a wrong form changes none of the comments that are shown for a criterion. -/
theorem testComments_malformed {comments : List (Comment Loc)} {x : Comment Loc} {e : String}
    (h : x.read = some (.error e)) (c : String × String) :
    testComments (x :: comments) c = testComments comments c := by
  simp [testComments, h]

/-- A comment of a wrong form changes none of the comments that are shown for a criterion or a term as its implementation. -/
theorem implementationComments_malformed {comments : List (Comment Loc)} {x : Comment Loc} {e : String}
    (h : x.read = some (.error e)) :
    (∀ c, implementationComments (x :: comments) c = implementationComments comments c) ∧
      ∀ t, termComments (x :: comments) t = termComments comments t := by
  simp [implementationComments, termComments, h]

/-- A comment of a wrong form changes none of the criteria that are shown as missing a link. -/
theorem missing_malformed {criteria : List Criterion} {links : List SpecLink}
    {comments : List (Comment Loc)} {x : Comment Loc} {e : String} (h : x.read = some (.error e)) :
    missing criteria links (x :: comments) = missing criteria links comments := by
  unfold missing
  congr 1
  funext c
  apply decide_eq_decide.mpr
  simp [testedBy, h]

end RequirementView

end

section
open FormalBases SpecLinks RequirementView TraceComments MissingLinks
open LinkRanges (Line Range range)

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
    a.area.1 < b.area.1 ∨ (a.area = b.area ∧ a.number ≤ b.number)
  with selectAll_pairwise
formalizes VIEW_001.term_links
  as ∀ (links : List SpecLink) (t d : String),
    d ∈ termLinks links t ↔ .term ⟨t, d⟩ ∈ links
  with mem_termLinks
formalizes VIEW_001.spec_links
  as ∀ (links : List SpecLink) (c : String × String) (d : String),
    d ∈ specLinks links c ↔ ∃ k, .criterion ⟨c, d, k⟩ ∈ links
  with mem_specLinks
formalizes VIEW_001.test_links
  as ∀ (files : List (String × List Line)) (c : String × String) (p : (String × Range) × List String),
    p ∈ testComments (files.flatMap fun f => LinkRanges.comments f.1 f.2) c ↔
      ∃ f ∈ files, ∃ i n crs ds, f.2[i]? = some (.comment n (.ok (.tests crs ds))) ∧ c ∈ crs ∧
        p = ((f.1, range f.2 i), ds)
  with testComments_ranges
formalizes VIEW_001.implementation_links
  as ∀ (files : List (String × List Line)) (c : String × String) (p : (String × Range) × List String),
    p ∈ implementationComments (files.flatMap fun f => LinkRanges.comments f.1 f.2) c ↔
      ∃ f ∈ files, ∃ i n crs ds, f.2[i]? = some (.comment n (.ok (.implements crs ds))) ∧ c ∈ crs ∧
        p = ((f.1, range f.2 i), ds)
  with implementationComments_ranges
formalizes VIEW_001.term_implementations
  as ∀ (files : List (String × List Line)) (t : String) (p : (String × Range) × List String),
    p ∈ termComments (files.flatMap fun f => LinkRanges.comments f.1 f.2) t ↔
      ∃ f ∈ files, ∃ i n ts ds, f.2[i]? = some (.comment n (.ok (.implementsTerms ts ds))) ∧ t ∈ ts ∧
        p = ((f.1, range f.2 i), ds)
  with termComments_ranges
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (criteria : List Criterion) (links : List SpecLink)
      (comments : List (Comment Loc)) (c : Criterion),
    c ∈ missing criteria links comments ↔ c ∈ criteria ∧
      ((c.level = .proved ∧ ∀ l, .criterion l ∈ links → l.criterion ≠ (c.requirementId, c.name)) ∨
        (c.level = .modelChecked ∧
          ¬ ∃ p : LinkedProperty, .criterion p.1 ∈ links ∧ p.1.criterion = (c.requirementId, c.name)) ∨
        (c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x))
  with mem_missing
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (fb : FormalBase) (links : List SpecLink)
      (comments : List (Comment Loc)) (c : Criterion),
    c.level = .tested → (c ∈ missing fb.criteria links comments ↔ c ∈ missingTests fb comments)
  with mem_missing_of_tested
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) → ∀ (c : String × String),
      testComments (x :: comments) c = testComments comments c
  with testComments_malformed
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (criteria : List Criterion) (comments : List (Comment Loc)) (id name : String)
      (level : VerificationLevels.Level),
    ⟨id, name, level⟩ ∈ missingImplementations criteria comments ↔ ⟨id, name, level⟩ ∈ criteria ∧
      ∀ x ∈ comments, ∀ crs ds, x.read = some (.ok (.implements crs ds)) → (id, name) ∉ crs
  with mem_missingImplementations
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (terms : List String) (comments : List (Comment Loc)) (t : String),
    t ∈ unimplementedTerms terms comments ↔ t ∈ terms ∧
      ∀ x ∈ comments, ∀ ts ds, x.read = some (.ok (.implementsTerms ts ds)) → t ∉ ts
  with mem_unimplementedTerms
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (links : List SpecLink) (comments : List (Comment Loc)) (l : TermLink),
    l ∈ unfollowedDefinitions links comments ↔ .term l ∈ links ∧
      ∀ x ∈ comments, ∀ ds, ((∃ crs, x.read = some (.ok (.implements crs ds))) ∨
        ∃ ts, x.read = some (.ok (.implementsTerms ts ds))) → l.declaration ∉ ds
  with mem_unfollowedDefinitions
formalizes VIEW_001.missing_links
  as ∀ (terms : List String) (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String)
      (cs : List Criterion),
    (t, cs) ∈ untypedTerms terms links criteria ↔
      t ∈ terms ∧ (∀ d, .term ⟨t, d⟩ ∉ links) ∧ cs ≠ [] ∧ cs = formalCriteria criteria t
  with mem_untypedTerms
formalizes VIEW_001.missing_links
  as ∀ (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ formalCriteria criteria t ↔
      (c.level = .modelChecked ∨ c.level = .proved) ∧ ∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs
  with mem_formalCriteria
formalizes VIEW_001.missing_links
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (terms : List String)
      (links : List SpecLink) (criteria : List (Criterion × List String)) (t : String) (cs : List Criterion),
    (t, cs) ∈ unusedTypes names signature terms links criteria ↔
      t ∈ terms ∧ (∃ d, .term ⟨t, d⟩ ∈ links) ∧ cs ≠ [] ∧ cs = unusingCriteria names signature links criteria t
  with mem_unusedTypes
formalizes VIEW_001.missing_links
  as ∀ (names : CriterionLink → List String) (signature : String → List String) (links : List SpecLink)
      (criteria : List (Criterion × List String)) (t : String) (c : Criterion),
    c ∈ unusingCriteria names signature links criteria t ↔
      (∃ refs, (c, refs) ∈ criteria ∧ t ∈ refs) ∧ claimsOf links c ≠ [] ∧
        ∀ l ∈ claimsOf links c, ∀ d, .term ⟨t, d⟩ ∈ links → uses names signature l d = false
  with mem_unusingCriteria
formalizes VIEW_001.missing_links
  as ∀ (Loc : Type) (followable : CriterionLink → List String) (links : List SpecLink) (criteria : List Criterion)
      (comments : List (Comment Loc)) (loc : Loc) (c : Criterion),
    (loc, c) ∈ missingFollows followable links criteria comments ↔
      c ∈ criteria ∧ (c.level = .modelChecked ∨ c.level = .proved) ∧ claimsOf links c ≠ [] ∧
        ∃ x ∈ comments, x.loc = loc ∧ ∃ crs ds, x.read = some (.ok (.implements crs ds)) ∧
          (c.requirementId, c.name) ∈ crs ∧ ∀ l, .criterion l ∈ links → l.criterion = (c.requirementId, c.name) →
            ∀ d ∈ followable l, d ∉ ds
  with mem_missingFollows
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) →
      (∀ c, implementationComments (x :: comments) c = implementationComments comments c) ∧
        ∀ t, termComments (x :: comments) t = termComments comments t
  with implementationComments_malformed
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (criteria : List Criterion) (links : List SpecLink)
      (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) →
      missing criteria links (x :: comments) = missing criteria links comments
  with RequirementView.missing_malformed
formalizes VIEW_001.malformed_comment
  as ∀ (Loc : Type) (criteria : List Criterion) (terms : List String) (links : List SpecLink)
      (comments : List (Comment Loc)) (x : Comment Loc) (e : String),
    x.read = some (.error e) →
      missingImplementations criteria (x :: comments) = missingImplementations criteria comments ∧
        unimplementedTerms terms (x :: comments) = unimplementedTerms terms comments ∧
        unfollowedDefinitions links (x :: comments) = unfollowedDefinitions links comments
  with MissingLinks.missing_malformed
formalizes VIEW_001.terms_shown
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ (refs : List String) (t : Glossary.Term),
      t ∈ Glossary.reachedTerms glossary refs ↔ t ∈ glossary ∧ Glossary.Refers glossary refs t.name
  with Glossary.mem_reachedTerms
formalizes VIEW_001.terms_shown
  as ∀ (ic : TraceCommentText.IdentChars) (glossary : List Glossary.Term), Glossary.Declared ic glossary →
    ∀ refs : List String, ((Glossary.reachedTerms glossary refs).map (·.name)).Nodup
  with Glossary.reachedTerms_nodup

end
