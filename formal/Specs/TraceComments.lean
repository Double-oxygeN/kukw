module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.DeclarationKinds
public import Specs.FormalBases
public import Specs.SpecLinks

/-!
# Spec: the check of the trace link comments of the implementation and the tests

What `kukw check-links` reports from the `kukw:` comments of the implementation
and the tests of a project, as a Lean function on what it sees of the formal
base and on the comments that it reads. It formalizes `TRACE_005`. The tests of
the implementation check the claim of each theorem with representative values.

A comment is the line comment at a location, such as a file and a line, as
`TRACE_004` reads it: not a trace link, a trace link of a wrong form with its
error, or a trace link with its criteria and spec declarations, or `kukw: end`,
for which this check reports nothing: `LinkRanges` states what it ends.
`TraceCommentText` states how the text of a comment is read. Which files and
lines are read (`TRACE_005.reads_comments`), and how a comment is read, are at the
boundary of this spec, and so are the definitions that a link lets code follow
(`TRACE_005.followed_definitions`, `TRACE_005.followed_model`,
`TRACE_005.not_followed`), the report (`TRACE_005.report`) and the exit
status (`TRACE_005.exit_status`). `FormalBases` gives the formal base,
its criteria and its declarations, and `DeclarationKinds` what a declaration is.

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `TRACE_005`.
-/

public section

namespace TraceComments

open DeclarationKinds FormalBases SpecLinks

/-- A trace link comment of the right form. -/
inductive Link where
  /-- `follows`, with the names of the types or the definitions that the code corresponds to. -/
  | follows (declarations : List String)
  /-- `tests`, with the criteria as pairs of an ID and a name, and the names after `checks`. -/
  | tests (criteria : List (String × String)) (checks : List String)
  /-- `end`, which links nothing, and ends the ranges of the links before it, as `LinkRanges` states. -/
  | rangeEnd

/-- The spec declarations that a link names, after `follows` or `checks`. -/
@[expose] def Link.declarations : Link → List String
  | .follows ds => ds
  | .tests _ ds => ds
  | .rangeEnd => []

/-- A line comment that the check reads, at a location of type `Loc`. -/
structure Comment (Loc : Type) where
  /-- Where the comment is, such as a file and a line. -/
  loc : Loc
  /-- The comment as `TRACE_004` reads it: `none` when it is not a trace link, or the trace link, or the error of its form. -/
  read : Option (Except String Link)

/-- What the check reports, with the location of the comment that it reports. -/
inductive Problem (Loc : Type) where
  /-- A trace link of a wrong form, with its error. -/
  | malformed (loc : Loc) (error : String)
  /-- A criterion after `tests` that is not a declared criterion of a declared requirement. -/
  | undeclaredCriterion (loc : Loc) (id name : String)
  /-- A criterion of a withdrawn requirement after `tests`. -/
  | withdrawnCriterion (loc : Loc) (id name : String)
  /-- A name after `follows` or `checks` that is not a declaration of the formal base. -/
  | unknownDeclaration (loc : Loc) (name : String)
  /-- A name after `checks` that is a declaration of the formal base, but neither a theorem nor a property, a temporal property or a trusted invariant. -/
  | notProposition (loc : Loc) (name : String)
  /-- A name after `follows` that is a declaration of the formal base, but neither a type linked to a term nor a definition that code can follow. -/
  | unlinkedDeclaration (loc : Loc) (name : String)
  /-- A criterion at `tested` that no test links to. -/
  | missingTest (criterion : Criterion)

variable {Loc : Type}

/-- Whether code can follow the declaration `name`: a spec links it to a term, or a link to a criterion lets code follow it. -/
@[expose] def canFollow (fb : FormalBase) (name : String) : Bool :=
  (linksToTerms fb.links).any (·.declaration == name) ||
    (linksToCriteria fb.links).any fun l => (fb.followable l).contains name

/-- What the check reports for the criterion `r`, as an ID and a name, that a comment at `loc` names. -/
@[expose] def criterionProblems (fb : FormalBase) (loc : Loc) (r : String × String) : List (Problem Loc) :=
  if r.1 ∈ fb.withdrawn then [.withdrawnCriterion loc r.1 r.2]
  else if fb.declares r.1 r.2 then []
  else [.undeclaredCriterion loc r.1 r.2]

/-- What the check reports for the spec declaration `name` at `loc`, after `checks` when `checks` holds and after `follows` otherwise. -/
@[expose] def declarationProblems (fb : FormalBase) (loc : Loc) (checks : Bool) (name : String) :
    List (Problem Loc) :=
  match fb.declaration name with
  | none => [.unknownDeclaration loc name]
  | some .other => if checks then [.notProposition loc name] else []
  | some _ => []

/-- What the check reports for the names `ds` after `follows` at `loc`, apart from those that are no declarations of the formal base: each that code cannot follow. -/
@[expose] def followProblems (fb : FormalBase) (loc : Loc) (ds : List String) : List (Problem Loc) :=
  (ds.filter fun d => (fb.declaration d).isSome && !canFollow fb d).map (.unlinkedDeclaration loc)

/-- What the check reports for one comment. -/
@[expose] def commentProblems (fb : FormalBase) (c : Comment Loc) : List (Problem Loc) :=
  match c.read with
  | none => []
  | some (.error e) => [.malformed c.loc e]
  | some (.ok (.follows ds)) => ds.flatMap (declarationProblems fb c.loc false) ++ followProblems fb c.loc ds
  | some (.ok (.tests crs ds)) =>
    crs.flatMap (criterionProblems fb c.loc) ++ ds.flatMap (declarationProblems fb c.loc true)
  | some (.ok .rangeEnd) => []

/-- The criteria that a comment names after `tests`, if it is a trace link of the right form. -/
@[expose] def testedBy (c : Comment Loc) : List (String × String) :=
  match c.read with
  | some (.ok (.tests crs _)) => crs
  | _ => []

/-- The criteria at `tested` that no comment among `comments` names after `tests`. -/
@[expose] def missingTests (fb : FormalBase) (comments : List (Comment Loc)) : List Criterion :=
  fb.criteria.filter fun c => c.level = .tested ∧ ∀ x ∈ comments, (c.requirementId, c.name) ∉ testedBy x

/-- What the check reports: for each comment, in order, what it reports for it, then the criteria at `tested` that no test links to. -/
@[expose] def problems (fb : FormalBase) (comments : List (Comment Loc)) : List (Problem Loc) :=
  comments.flatMap (commentProblems fb) ++ (missingTests fb comments).map .missingTest

/-! ## What one reference or declaration reports -/

/-- Code cannot follow a declaration exactly when no spec links it to a term and no link to a criterion lets code follow it. -/
theorem canFollow_eq_false_iff {fb : FormalBase} {name : String} :
    canFollow fb name = false ↔
      (∀ l, .term l ∈ fb.links → l.declaration ≠ name) ∧ ∀ l, .criterion l ∈ fb.links → name ∉ fb.followable l := by
  simp [canFollow, mem_linksToTerms, mem_linksToCriteria]

/-- A name after `follows` is reported when it is a declaration of the formal base that code cannot follow. -/
theorem mem_followProblems {fb : FormalBase} {loc : Loc} {ds : List String} {p : Problem Loc} :
    p ∈ followProblems fb loc ds ↔
      ∃ d ∈ ds, p = .unlinkedDeclaration loc d ∧ fb.declaration d ≠ none ∧
        (∀ l, .term l ∈ fb.links → l.declaration ≠ d) ∧ ∀ l, .criterion l ∈ fb.links → d ∉ fb.followable l := by
  simp only [followProblems, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    Option.isSome_iff_ne_none, canFollow_eq_false_iff]
  constructor
  · rintro ⟨d, ⟨hd, hn, h⟩, rfl⟩
    exact ⟨d, hd, rfl, hn, h⟩
  · rintro ⟨d, hd, rfl, hn, h⟩
    exact ⟨d, ⟨hd, hn, h⟩, rfl⟩

/-- A criterion that a comment names is reported as withdrawn when its requirement is withdrawn, and as not declared when its requirement is not withdrawn and it is not declared. -/
theorem mem_criterionProblems {fb : FormalBase} {loc : Loc} {r : String × String} {p : Problem Loc} :
    p ∈ criterionProblems fb loc r ↔
      (p = .withdrawnCriterion loc r.1 r.2 ∧ r.1 ∈ fb.withdrawn) ∨
        (p = .undeclaredCriterion loc r.1 r.2 ∧ r.1 ∉ fb.withdrawn ∧ ¬ fb.declares r.1 r.2) := by
  unfold criterionProblems
  split_ifs <;> simp_all

/-- A spec declaration is reported when it is not a declaration of the formal base, and, after `checks`, when it is neither a theorem nor a property, a temporal property or a trusted invariant. -/
theorem mem_declarationProblems {fb : FormalBase} {loc : Loc} {checks : Bool} {name : String}
    {p : Problem Loc} :
    p ∈ declarationProblems fb loc checks name ↔
      (p = .unknownDeclaration loc name ∧ fb.declaration name = none) ∨
        (p = .notProposition loc name ∧ checks = true ∧ fb.declaration name = some .other) := by
  unfold declarationProblems
  split
  · simp_all
  · split <;> simp_all
  · rename_i d hd hne
    cases d <;> simp_all

/-! ## What the check reports -/

/-- What the check reports is what it reports for some comment, or a criterion at `tested` that no test links to. -/
theorem mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {p : Problem Loc} :
    p ∈ problems fb comments ↔
      (∃ c ∈ comments, p ∈ commentProblems fb c) ∨ ∃ x ∈ missingTests fb comments, p = .missingTest x := by
  simp [problems, List.mem_flatMap, eq_comm]

/-- What the check reports for one comment, by what the comment is. -/
theorem mem_commentProblems {fb : FormalBase} {c : Comment Loc} {p : Problem Loc} :
    p ∈ commentProblems fb c ↔
      (∃ e, c.read = some (.error e) ∧ p = .malformed c.loc e) ∨
      (∃ ds, c.read = some (.ok (.follows ds)) ∧
        ((∃ d ∈ ds, p ∈ declarationProblems fb c.loc false d) ∨ p ∈ followProblems fb c.loc ds)) ∨
      (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧
        ((∃ r ∈ crs, p ∈ criterionProblems fb c.loc r) ∨ ∃ d ∈ ds, p ∈ declarationProblems fb c.loc true d)) := by
  obtain ⟨loc, read⟩ := c
  cases read with
  | none => simp [commentProblems]
  | some r =>
    cases r with
    | error e => simp [commentProblems]
    | ok l =>
      cases l with
      | follows ds => simp [commentProblems]
      | tests crs ds =>
        simp only [commentProblems, List.mem_append, List.mem_flatMap, reduceCtorEq, false_and, exists_false,
          false_or, Option.some.injEq, Except.ok.injEq, Link.tests.injEq]
        exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ => h₁ ▸ h₂ ▸ h⟩
      | rangeEnd => simp [commentProblems]

/-- The criteria that a comment names after `tests` are those of a comment of `tests` of the right form. -/
theorem mem_testedBy {c : Comment Loc} {r : String × String} :
    r ∈ testedBy c ↔ ∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ r ∈ crs := by
  obtain ⟨loc, read⟩ := c
  cases read with
  | none => simp [testedBy]
  | some r =>
    cases r with
    | error e => simp [testedBy]
    | ok l => cases l <;> simp [testedBy]

/-- The lemmas that take a problem apart into what is reported for which comment. -/
local macro "simp_problems" : tactic =>
  `(tactic| simp only [mem_problems, mem_commentProblems, mem_criterionProblems, mem_followProblems,
    mem_declarationProblems, List.mem_map, reduceCtorEq, false_and, and_false, exists_false, or_false,
    false_or, Problem.malformed.injEq, Problem.undeclaredCriterion.injEq, Problem.withdrawnCriterion.injEq,
    Problem.unknownDeclaration.injEq, Problem.notProposition.injEq,
    Problem.unlinkedDeclaration.injEq, Problem.missingTest.injEq, true_and])

/-- A trace link of a wrong form is reported, with its error, exactly where it is. -/
theorem malformed_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {loc : Loc} {error : String} :
    .malformed loc error ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ c.read = some (.error error) := by
  simp_problems
  constructor
  · rintro ⟨c, hc, e, hr, rfl, rfl⟩
    exact ⟨c, hc, rfl, hr⟩
  · rintro ⟨c, hc, rfl, hr⟩
    exact ⟨c, hc, _, hr, rfl, rfl⟩

/-- A criterion that a comment names is reported as not declared exactly when its requirement is not withdrawn and it is not a declared criterion of a declared requirement. -/
theorem undeclaredCriterion_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {loc : Loc}
    {id name : String} :
    .undeclaredCriterion loc id name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ (id, name) ∈ crs) ∧ id ∉ fb.withdrawn ∧ ¬ fb.declares id name := by
  simp_problems
  constructor
  · rintro ⟨c, hc, crs, ds, hr, ⟨a, b⟩, hi, ⟨rfl, rfl, rfl⟩, hw, hd⟩
    exact ⟨c, hc, rfl, ⟨crs, ds, hr, hi⟩, hw, hd⟩
  · rintro ⟨c, hc, rfl, ⟨crs, ds, hr, hi⟩, hw, hd⟩
    exact ⟨c, hc, crs, ds, hr, (id, name), hi, ⟨rfl, rfl, rfl⟩, hw, hd⟩

/-- A criterion that a comment names is reported as withdrawn exactly when its requirement is withdrawn. -/
theorem withdrawnCriterion_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {loc : Loc}
    {id name : String} :
    .withdrawnCriterion loc id name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ (id, name) ∈ crs) ∧ id ∈ fb.withdrawn := by
  simp_problems
  constructor
  · rintro ⟨c, hc, crs, ds, hr, ⟨a, b⟩, hi, ⟨rfl, rfl, rfl⟩, hw⟩
    exact ⟨c, hc, rfl, ⟨crs, ds, hr, hi⟩, hw⟩
  · rintro ⟨c, hc, rfl, ⟨crs, ds, hr, hi⟩, hw⟩
    exact ⟨c, hc, crs, ds, hr, (id, name), hi, ⟨rfl, rfl, rfl⟩, hw⟩

/-- A name after `follows` or `checks` is reported exactly when it is not a declaration of the formal base. -/
theorem unknownDeclaration_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {loc : Loc}
    {name : String} :
    .unknownDeclaration loc name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ l, c.read = some (.ok l) ∧ name ∈ l.declarations) ∧
        fb.declaration name = none := by
  simp_problems
  constructor
  · rintro ⟨c, hc, ⟨_, hr, d, hd, ⟨rfl, rfl⟩, hn⟩ | ⟨_, _, hr, d, hd, ⟨rfl, rfl⟩, hn⟩⟩ <;>
      exact ⟨c, hc, rfl, ⟨_, hr, hd⟩, hn⟩
  · rintro ⟨c, hc, rfl, ⟨l, hr, hd⟩, hn⟩
    cases l with
    | follows ds => exact ⟨c, hc, .inl ⟨ds, hr, name, hd, ⟨rfl, rfl⟩, hn⟩⟩
    | tests crs ds => exact ⟨c, hc, .inr ⟨crs, ds, hr, name, hd, ⟨rfl, rfl⟩, hn⟩⟩
    | rangeEnd => simp [Link.declarations] at hd

/-- A name after `checks` is reported as not a proposition exactly when it is a declaration of the formal base that is neither a theorem nor a property, a temporal property or a trusted invariant. -/
theorem notProposition_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {loc : Loc}
    {name : String} :
    .notProposition loc name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ name ∈ ds) ∧
        ∃ d, fb.declaration name = some d ∧ d ≠ .theorem ∧ (¬ ∃ p : VeilProperty, p.1 = d) ∧
          (¬ ∃ p : TemporalProperty, p.1 = d) ∧ d ≠ .trustedInvariant := by
  have other : (∃ d, fb.declaration name = some d ∧ d ≠ .theorem ∧ (¬ ∃ p : VeilProperty, p.1 = d) ∧
          (¬ ∃ p : TemporalProperty, p.1 = d) ∧ d ≠ .trustedInvariant) ↔
      fb.declaration name = some .other := by
    cases fb.declaration name with
    | none => simp
    | some d => cases d <;> simp
  rw [other]
  simp_problems
  constructor
  · rintro ⟨c, hc, crs, ds, hr, _, hd, ⟨rfl, rfl⟩, hn⟩
    exact ⟨c, hc, rfl, ⟨crs, ds, hr, hd⟩, hn⟩
  · rintro ⟨c, hc, rfl, ⟨crs, ds, hr, hd⟩, hn⟩
    exact ⟨c, hc, crs, ds, hr, _, hd, ⟨rfl, rfl⟩, hn⟩

/--
A name after `follows` is reported as not to be followed exactly when it is a
declaration of the formal base that no spec links to a term and that no link to a
criterion lets code follow.
-/
theorem unlinkedDeclaration_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {loc : Loc}
    {name : String} :
    .unlinkedDeclaration loc name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ ds, c.read = some (.ok (.follows ds)) ∧ name ∈ ds) ∧
        fb.declaration name ≠ none ∧ (∀ l, .term l ∈ fb.links → l.declaration ≠ name) ∧
          ∀ l, .criterion l ∈ fb.links → name ∉ fb.followable l := by
  simp_problems
  constructor
  · rintro ⟨c, hc, ds, hr, d, hd, ⟨rfl, rfl⟩, hn, ht, hl⟩
    exact ⟨c, hc, rfl, ⟨ds, hr, hd⟩, hn, ht, hl⟩
  · rintro ⟨c, hc, rfl, ⟨ds, hr, hd⟩, hn, ht, hl⟩
    exact ⟨c, hc, ds, hr, name, hd, ⟨rfl, rfl⟩, hn, ht, hl⟩

/-- A criterion is reported as missing a test exactly when it is a criterion at `tested` that no comment of the right form names after `tests`. -/
theorem missingTest_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {x : Criterion} :
    .missingTest x ∈ problems fb comments ↔
      x ∈ fb.criteria ∧ x.level = .tested ∧
        ∀ c ∈ comments, ∀ crs ds, c.read = some (.ok (.tests crs ds)) → (x.requirementId, x.name) ∉ crs := by
  simp_problems
  simp only [exists_eq_right', missingTests, List.mem_filter, decide_eq_true_eq, mem_testedBy, not_exists, not_and]

/-- A criterion that is not at `tested` is never reported as missing a test. -/
theorem missingTest_not_mem_problems {fb : FormalBase} {comments : List (Comment Loc)} {x : Criterion}
    (h : x.level ≠ .tested) : .missingTest x ∉ problems fb comments := by
  rw [missingTest_mem_problems]
  exact fun ⟨_, hx, _⟩ => h hx

/-! ## What is not reported -/

/-- A line comment that is not a trace link changes nothing in what the check reports. -/
theorem problems_cons_of_read_none {fb : FormalBase} {comments : List (Comment Loc)} {c : Comment Loc}
    (h : c.read = none) : problems fb (c :: comments) = problems fb comments := by
  have hc : commentProblems fb c = [] := by simp [commentProblems, h]
  have ht : testedBy c = [] := by simp [testedBy, h]
  simp only [problems, missingTests, List.flatMap_cons, hc, List.nil_append, List.forall_mem_cons, ht,
    List.not_mem_nil, not_false_eq_true, true_and]

/-- A comment of `follows` whose names are all declarations of the formal base that a spec links to a term, or that a link to a criterion lets code follow, is not reported. -/
theorem commentProblems_follows_eq_nil {fb : FormalBase} {c : Comment Loc} {ds : List String}
    (h : c.read = some (.ok (.follows ds)))
    (hd : ∀ d ∈ ds, fb.declaration d ≠ none ∧
      ((∃ l, .term l ∈ fb.links ∧ l.declaration = d) ∨ ∃ l, .criterion l ∈ fb.links ∧ d ∈ fb.followable l)) :
    commentProblems fb c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  rcases mem_commentProblems.mp hp with ⟨_, he, _⟩ | ⟨_, he, hp⟩ | ⟨_, _, he, _⟩ <;>
    simp only [h, Option.some.injEq, Except.ok.injEq, Link.follows.injEq, reduceCtorEq] at he
  subst he
  rcases hp with ⟨d, hi, hp⟩ | hp
  · rcases mem_declarationProblems.mp hp with ⟨_, hn⟩ | ⟨_, hf, _⟩
    · exact (hd d hi).1 hn
    · cases hf
  · obtain ⟨d, hi, -, -, ht, hl⟩ := mem_followProblems.mp hp
    rcases (hd d hi).2 with ⟨l, hm, he⟩ | ⟨l, hm, he⟩
    · exact ht l hm he
    · exact hl l hm he

/-- A comment of `tests` whose references are declared criteria of requirements that are not withdrawn, and whose names after `checks` are theorems, properties, temporal properties or trusted invariants of the formal base, is not reported. -/
theorem commentProblems_tests_eq_nil {fb : FormalBase} {c : Comment Loc} {crs : List (String × String)}
    {ds : List String} (h : c.read = some (.ok (.tests crs ds)))
    (hr : ∀ r ∈ crs, r.1 ∉ fb.withdrawn ∧ fb.declares r.1 r.2)
    (hd : ∀ d ∈ ds, fb.declaration d = some .theorem ∨ fb.declaration d = some .property ∨
      fb.declaration d = some .temporal ∨
      fb.declaration d = some .trustedInvariant) :
    commentProblems fb c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  rcases mem_commentProblems.mp hp with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, _, he, hp⟩ <;>
    simp only [h, Option.some.injEq, Except.ok.injEq, Link.tests.injEq, reduceCtorEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases hp with ⟨r, hi, hp⟩ | ⟨d, hdi, hp⟩
  · rcases mem_criterionProblems.mp hp with ⟨_, hw⟩ | ⟨_, _, hq⟩
    · exact (hr r hi).1 hw
    · exact hq (hr r hi).2
  · rcases mem_declarationProblems.mp hp with ⟨_, hn⟩ | ⟨_, _, hn⟩ <;>
      rcases hd d hdi with ht | ht | ht | ht <;> simp [ht] at hn

end TraceComments

end

section
open DeclarationKinds FormalBases SpecLinks TraceComments

formalizes trace_link_comment with Link

formalizes TRACE_005.malformed
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (loc : Loc) (error : String),
    .malformed loc error ∈ problems fb comments ↔ ∃ c ∈ comments, c.loc = loc ∧ c.read = some (.error error)
  with malformed_mem_problems

formalizes TRACE_005.criterion_resolved
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (loc : Loc) (id name : String),
    .undeclaredCriterion loc id name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ (id, name) ∈ crs) ∧ id ∉ fb.withdrawn ∧ ¬ fb.declares id name
  with undeclaredCriterion_mem_problems
formalizes TRACE_005.criterion_resolved
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (loc : Loc) (id name : String),
    .withdrawnCriterion loc id name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ (id, name) ∈ crs) ∧ id ∈ fb.withdrawn
  with withdrawnCriterion_mem_problems

formalizes TRACE_005.follows_linked
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (loc : Loc) (name : String),
    .unlinkedDeclaration loc name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ ds, c.read = some (.ok (.follows ds)) ∧ name ∈ ds) ∧
        fb.declaration name ≠ none ∧ (∀ l, .term l ∈ fb.links → l.declaration ≠ name) ∧
          ∀ l, .criterion l ∈ fb.links → name ∉ fb.followable l
  with unlinkedDeclaration_mem_problems
formalizes TRACE_005.declaration_resolved
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (loc : Loc) (name : String),
    .unknownDeclaration loc name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ l, c.read = some (.ok l) ∧ name ∈ l.declarations) ∧
        fb.declaration name = none
  with unknownDeclaration_mem_problems

formalizes TRACE_005.checks_proposition
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (loc : Loc) (name : String),
    .notProposition loc name ∈ problems fb comments ↔
      ∃ c ∈ comments, c.loc = loc ∧ (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧ name ∈ ds) ∧
        ∃ d, fb.declaration name = some d ∧ d ≠ .theorem ∧ (¬ ∃ p : VeilProperty, p.1 = d) ∧
          (¬ ∃ p : TemporalProperty, p.1 = d) ∧ d ≠ .trustedInvariant
  with notProposition_mem_problems

formalizes TRACE_005.missing_test
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (x : Criterion),
    .missingTest x ∈ problems fb comments ↔
      x ∈ fb.criteria ∧ x.level = .tested ∧
        ∀ c ∈ comments, ∀ crs ds, c.read = some (.ok (.tests crs ds)) → (x.requirementId, x.name) ∉ crs
  with missingTest_mem_problems
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (x : Criterion),
    x.level ≠ .tested → .missingTest x ∉ problems fb comments
  with missingTest_not_mem_problems

formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (p : Problem Loc),
    p ∈ problems fb comments ↔
      (∃ c ∈ comments, p ∈ commentProblems fb c) ∨ ∃ x ∈ missingTests fb comments, p = .missingTest x
  with mem_problems
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (c : Comment Loc) (p : Problem Loc),
    p ∈ commentProblems fb c ↔
      (∃ e, c.read = some (.error e) ∧ p = .malformed c.loc e) ∨
      (∃ ds, c.read = some (.ok (.follows ds)) ∧
        ((∃ d ∈ ds, p ∈ declarationProblems fb c.loc false d) ∨ p ∈ followProblems fb c.loc ds)) ∨
      (∃ crs ds, c.read = some (.ok (.tests crs ds)) ∧
        ((∃ r ∈ crs, p ∈ criterionProblems fb c.loc r) ∨ ∃ d ∈ ds, p ∈ declarationProblems fb c.loc true d))
  with mem_commentProblems
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (loc : Loc) (ds : List String) (p : Problem Loc),
    p ∈ followProblems fb loc ds ↔
      ∃ d ∈ ds, p = .unlinkedDeclaration loc d ∧ fb.declaration d ≠ none ∧
        (∀ l, .term l ∈ fb.links → l.declaration ≠ d) ∧ ∀ l, .criterion l ∈ fb.links → d ∉ fb.followable l
  with mem_followProblems
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (loc : Loc) (r : String × String) (p : Problem Loc),
    p ∈ criterionProblems fb loc r ↔
      (p = .withdrawnCriterion loc r.1 r.2 ∧ r.1 ∈ fb.withdrawn) ∨
        (p = .undeclaredCriterion loc r.1 r.2 ∧ r.1 ∉ fb.withdrawn ∧ ¬ fb.declares r.1 r.2)
  with mem_criterionProblems
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (loc : Loc) (checks : Bool) (name : String) (p : Problem Loc),
    p ∈ declarationProblems fb loc checks name ↔
      (p = .unknownDeclaration loc name ∧ fb.declaration name = none) ∨
        (p = .notProposition loc name ∧ checks = true ∧ fb.declaration name = some .other)
  with mem_declarationProblems
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (comments : List (Comment Loc)) (c : Comment Loc),
    c.read = none → problems fb (c :: comments) = problems fb comments
  with problems_cons_of_read_none
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (c : Comment Loc) (ds : List String),
    c.read = some (.ok (.follows ds)) →
      (∀ d ∈ ds, fb.declaration d ≠ none ∧
        ((∃ l, .term l ∈ fb.links ∧ l.declaration = d) ∨ ∃ l, .criterion l ∈ fb.links ∧ d ∈ fb.followable l)) →
      commentProblems fb c = []
  with commentProblems_follows_eq_nil
formalizes TRACE_005.nothing_else
  as ∀ (Loc : Type) (fb : FormalBase) (c : Comment Loc) (crs : List (String × String)) (ds : List String),
    c.read = some (.ok (.tests crs ds)) → (∀ r ∈ crs, r.1 ∉ fb.withdrawn ∧ fb.declares r.1 r.2) →
    (∀ d ∈ ds, fb.declaration d = some .theorem ∨ fb.declaration d = some .property ∨
      fb.declaration d = some .temporal ∨
      fb.declaration d = some .trustedInvariant) → commentProblems fb c = []
  with commentProblems_tests_eq_nil

end
