module

public import Kukw.MissingLinks
meta import Kukw.MissingLinks

/-!
Tests for `Kukw.MissingLinks`.

The functions are tested against the spec `MissingLinks` in the formal base:
each test checks the claims of the theorems that its `kukw:` comment names
after `checks`, with representative values. The criteria, the terms and the
declarations are fictional. How `kukw check-links` reports what is missing in a
project is tested in `scripts/test-trace-comments.py`.
-/

open Lean Kukw Kukw.MissingLinks

/-- A criterion of a fictional requirement at the level `level`, whose response is `response`. -/
meta def missingCrit (name : Name) (level : VerificationLevel) (response : TermText := "do it") : Criterion :=
  { requirementId := `MISS_001, name, statement := "", pattern := { response }, level }

/-- Criteria at every verification level. -/
meta def missingCriteria : Array Criterion :=
  #[missingCrit `a .untested, missingCrit `b .tested, missingCrit `c .modelChecked, missingCrit `d .proved]

/--
A fictional glossary, in which `c` refers to `b`, and `b` to `a`, and in which
`other` and `last` refer to terms, but nothing refers to them.
-/
meta def missingGlossary : Array GlossaryTerm := #[
  { name := `a, definition := "the first" },
  { name := `b, display := some "term b", definition := { parts := [.text "after ", .term `a] } },
  { name := `other, definition := { parts := [.term `a] } },
  { name := `c, display := some "term c", definition := { parts := [.text "after ", .term `b, .text " and ", .term `b] } },
  { name := `last, definition := { parts := [.term `other] } }]

/-- The comments of the lines `lines` of a file. -/
meta def missingComments (lines : List String) : Array TraceCommentCheck.Comment :=
  TraceCommentCheck.read "a.lean" "--" ("\n".intercalate lines)

/-! ## Criteria without an implementation -/

-- A criterion at every level needs an implementation, and a test is none.
-- kukw: tests TRACE_007.missing_implementation; checks MissingLinks.mem_missingImplementations
#guard (missingImplementations missingCriteria #[]).map (·.name) == #[`a, `b, `c, `d]
-- kukw: tests TRACE_007.missing_implementation; checks MissingLinks.mem_missingImplementations, MissingLinks.mem_implementedBy
#guard (missingImplementations missingCriteria (missingComments ["-- kukw: implements MISS_001.a, MISS_001.d; follows Spec.gone",
    "-- kukw: tests MISS_001.b", "-- kukw: implements c"])).map (·.name) == #[`b, `c]

/-! ## Terms without an implementation -/

-- kukw: tests TRACE_007.unimplemented_term; checks MissingLinks.mem_unimplementedTerms
#guard (unimplementedTerms missingGlossary (missingComments ["-- kukw: implements a, c", "-- kukw: implements b; follows Spec.b",
    "-- kukw: implements MISS_001.last"])).map (·.name) == #[`other, `last]

/-! ## Types that no implementation follows -/

-- A type linked to two terms is followed when a comment names it for one
-- of them. A name after `checks` does not count.
-- kukw: tests TRACE_007.unfollowed_definition; checks MissingLinks.mem_unfollowedDefinitions
#guard (unfollowedDefinitions #[{ term := `a, decl := `Spec.a }, { term := `b, decl := `Spec.a }, { term := `b, decl := `Spec.b },
      { term := `c, decl := `Spec.c }]
    (missingComments ["-- kukw: implements a; follows Spec.a", "-- kukw: tests MISS_001.b; checks Spec.b",
      "-- kukw: implements MISS_001.c; follows Spec.c"])).map (fun l => (l.term, l.decl)) == #[(`b, `Spec.b)]

/-! ## Terms that no criterion refers to -/

-- The terms are reached directly and through definitions, each once, in the
-- order of the glossary, and no other term is.
-- kukw: tests VIEW_001.terms_shown; checks Glossary.mem_reachedTerms, Glossary.reachedTerms_nodup
#guard (reachedTerms missingGlossary [`c, `c]).map (·.name) == #[`a, `b, `c]
-- kukw: tests VIEW_001.terms_shown; checks Glossary.mem_reachedTerms, Glossary.reachedTerms_nodup
#guard (reachedTerms missingGlossary [`b, `a]).map (·.name) == #[`a, `b] && (reachedTerms missingGlossary []).isEmpty

-- A term that only an unreferenced term refers to is not referred to either.
-- kukw: tests TRACE_007.unreferenced_term; checks MissingLinks.mem_unreferencedTerms, Glossary.mem_reachedTerms
#guard (unreferencedTerms missingGlossary (missingCriteria.push
    (missingCrit `e .untested { parts := [.text "use ", .term `c] }))).map (·.name) == #[`other, `last]
-- kukw: tests TRACE_007.unreferenced_term; checks MissingLinks.mem_unreferencedTerms
#guard (unreferencedTerms missingGlossary missingCriteria).size == 5

/-! ## The types of terms -/

-- A term with more than one link is reported with all its types, also when both
-- links name the same type.
-- kukw: tests TRACE_007.several_types; checks MissingLinks.mem_severalTypes, MissingLinks.mem_linkedTypes
#guard (severalTypes missingGlossary #[{ term := `b, decl := `Spec.B }, { term := `a, decl := `Spec.A }, { term := `b, decl := `Spec.B' },
      { term := `c, decl := `Spec.C }, { term := `c, decl := `Spec.C }]).map (fun (t, types) => (t.name, types)) ==
    #[(`b, #[`Spec.B, `Spec.B']), (`c, #[`Spec.C, `Spec.C])]
-- kukw: tests TRACE_007.several_types; checks MissingLinks.mem_severalTypes
#guard (severalTypes missingGlossary #[]).isEmpty

/-- Criteria at every verification level that refer to `c`, whose definition refers to `b`, and one at `proved` that also refers to `a`. -/
meta def referringCriteria : Array Criterion :=
  let useC : TermText := { parts := [.text "use ", .term `c] }
  #[missingCrit `p .untested useC, missingCrit `q .tested useC, missingCrit `r .modelChecked useC, missingCrit `s .proved useC,
    { missingCrit `t .proved with pattern := {
        state := some { parts := [.term `a, .text " holds"] }, response := { parts := [.text "use ", .term `c, .term `c] } } }]

-- A criterion at `modelChecked` or `proved` needs a type for each term that one
-- of its slots refers to, but not for one that only a definition refers to.
-- kukw: tests TRACE_007.untyped_term, VIEW_001.missing_links; checks MissingLinks.mem_untypedTerms, MissingLinks.mem_formalCriteria
#guard (untypedTerms missingGlossary #[] referringCriteria).map (fun (t, cs) => (t.name, cs.map (·.name))) ==
    #[(`a, #[`t]), (`c, #[`r, `s, `t])]
-- A link of any spec is enough, and a criterion below these levels needs no type.
-- kukw: tests TRACE_007.untyped_term, VIEW_001.missing_links; checks MissingLinks.mem_untypedTerms, MissingLinks.mem_formalCriteria
#guard (untypedTerms missingGlossary #[{ term := `c, decl := `Spec.C }] referringCriteria).map (·.1.name) == #[`a] &&
  (untypedTerms missingGlossary #[] (referringCriteria.extract 0 2)).isEmpty

/-! ## The use of the types -/

/-- A link of the declaration `decl` to the criterion `name`, whose claim names `names`. -/
meta def claim (name decl : Name) (linked : Linked) (names : Array Name := #[]) : TraceLink :=
  { requirementId := `MISS_001, criterion := `MISS_001 ++ name, decl, linked, names }

/-- The names in the types of fictional declarations: `Spec.field` is a field of the type `Spec.A`. -/
meta def signature : Name → Array Name
  | `Spec.field => #[`Spec.S, `Spec.A]
  | _ => #[]

-- The claims of a criterion at `proved` are those of theorems and temporal
-- properties, and those of one at `modelChecked` those of properties.
-- kukw: tests TRACE_007.type_use, TRACE_007.unused_type; checks MissingLinks.mem_claimsOf
#guard
  let links := #[claim `d `thm .theorem, claim `d `about .modelTheorem, claim `d `prop (.property #[]), claim `d `always (.temporal #[] #[]),
    claim `d `act .modelDeclaration, claim `c `thm .theorem, claim `c `prop (.property #[]), claim `c `act .modelDeclaration,
    claim `b `prop (.property #[]), claim `b `thm .theorem]
  missingCriteria.map (fun c => (claimsOf links c).map (·.decl)) == #[#[], #[], #[`prop], #[`thm, `about, `always]]

-- A claim uses a type that it names, or that occurs in the type of what it names.
-- kukw: tests TRACE_007.type_use; checks MissingLinks.uses_iff
#guard uses signature (claim `d `thm .theorem #[`Spec.A]) `Spec.A && uses signature (claim `d `thm .theorem #[`Spec.field]) `Spec.A &&
  !uses signature (claim `d `thm .theorem #[`Spec.S]) `Spec.A && !uses signature (claim `d `thm .theorem) `Spec.A

-- `s` and `t` refer to `c`, and `t` also to `a`, in a condition. One claim that uses
-- the type is enough. A criterion without a claim is not reported, such as `r`, and
-- neither is a term without a type.
-- kukw: tests TRACE_007.unused_type, VIEW_001.missing_links; checks MissingLinks.mem_unusedTypes, MissingLinks.mem_unusingCriteria
#guard
  let types : Array TermLink := #[{ term := `a, decl := `Spec.A }, { term := `c, decl := `Spec.C }]
  let unused (types : Array TermLink) (links : Array TraceLink) :=
    (unusedTypes signature missingGlossary types referringCriteria links).map fun (t, cs) => (t.name, cs.map (·.name))
  let other := claim `s `other .theorem #[`Spec.S]
  unused types #[other, claim `t `thm .theorem #[`Spec.C]] == #[(`a, #[`t]), (`c, #[`s])] &&
    unused types #[other, claim `s `thm .theorem #[`Spec.C], claim `t `thm .theorem #[`Spec.field, `Spec.C]] == #[] &&
    unused types #[claim `r `prop (.property #[]) #[`Spec.S], claim `q `thm .theorem] == #[(`c, #[`r])] &&
    unused types #[claim `r `act .modelDeclaration] == #[] && unused #[] #[other] == #[]

/-! ## The definitions that code follows -/

/-- Links with the definitions that they let the code follow: `d` has two claims, and `c` one and an action; `a` and `b` have none. -/
meta def followableLinks : Array (TraceLink × NameSet) := #[
  (claim `d `thm .theorem, .ofList [`Spec.size]), (claim `d `always (.temporal #[] #[]), .ofList [`Spec.act, `Spec.set]),
  (claim `c `prop (.property #[]), .ofList [`Spec.act]), (claim `c `act .modelDeclaration, .ofList [`Spec.other]),
  (claim `b `thm .theorem, .ofList [`Spec.size])]

/-- The lines of the comments `lines` that follow no definition of a criterion that they name, with the criterion. -/
meta def unfollowing (lines : List String) : Array (Nat × Name) :=
  (missingFollows followableLinks missingCriteria (missingComments lines)).map fun (loc, c) => (loc.line, c.name)

-- One definition of one of the links to it is enough, for each criterion that the
-- comment names, also of a link that states no claim, such as one of an action. A criterion without a claim, or below `modelChecked`, asks for none, and
-- neither does a comment of a test, of a term or of a wrong form.
-- kukw: tests TRACE_007.missing_follows, VIEW_001.missing_links; checks MissingLinks.mem_missingFollows, MissingLinks.level_of_claimsOf, MissingLinks.missingFollows_malformed
#guard unfollowing ["-- kukw: implements MISS_001.d", "-- kukw: implements MISS_001.d, MISS_001.d; follows Spec.gone",
    "-- kukw: implements MISS_001.d; follows Spec.set", "-- kukw: implements MISS_001.c, MISS_001.d; follows Spec.size",
    "-- kukw: implements MISS_001.c, MISS_001.d; follows Spec.act", "-- kukw: implements MISS_001.c; follows Spec.other",
    "-- kukw: implements MISS_001.a, MISS_001.b", "-- kukw: tests MISS_001.d", "-- kukw: implements c", "-- kukw: implements MISS_001"] ==
  #[(1, `d), (2, `d), (4, `c)]
-- kukw: tests TRACE_007.missing_follows; checks MissingLinks.mem_missingFollows
#guard (missingFollows #[(claim `d `act .modelDeclaration, .ofList [`Spec.act])] missingCriteria
  (missingComments ["-- kukw: implements MISS_001.d"])).isEmpty

/-! ## Comments of a wrong form -/

-- A comment of a wrong form names nothing.
-- kukw: tests TRACE_007.missing_implementation, TRACE_007.unimplemented_term, TRACE_007.unfollowed_definition, VIEW_001.malformed_comment; checks MissingLinks.missing_malformed
#guard
  let wrong := missingComments ["-- kukw: implements MISS_001.a, a; follows Spec.a", "-- kukw: implements MISS_001"]
  (missingImplementations missingCriteria wrong).size == 4 && (unimplementedTerms missingGlossary wrong).size == 5 &&
    (unfollowedDefinitions #[{ term := `a, decl := `Spec.a }] wrong).size == 1

/-! ## The report -/

-- kukw: tests TRACE_007.report
#guard ({
    criterionCount := 4, termCount := 1, criteria := #[missingCrit `b .tested], terms := #[missingGlossary[0]!]
    definitions := #[{ term := `a, decl := `Spec.a }], unreferenced := #[missingGlossary[0]!]
    repeated := #[(missingGlossary[1]!, #[`Spec.B, `Spec.B'])], untyped := #[(missingGlossary[0]!, #[missingCrit `d .proved, missingCrit `c .modelChecked])]
    unused := #[(missingGlossary[1]!, #[missingCrit `d .proved, missingCrit `c .modelChecked])]
    unfollowing := #[({ file := "a.lean", line := 3 }, missingCrit `d .proved)] } : Result).lines == #[
  "Checked the implementation of 4 criteria and 1 term.",
  "error: MISS_001.b has no implementation: no comment names it with `implements`",
  "error: the term a has no implementation: no comment names it with `implements`",
  "error: Spec.a is linked to the term a, but no implementation follows it with `follows`",
  "error: no acceptance criterion refers to the term a",
  "error: the term b is linked more than once, to Spec.B, Spec.B': one type represents a term in all specs",
  "error: no spec links a type to the term a with `formalizes`, but criteria at modelChecked or proved refer to it: MISS_001.d, MISS_001.c",
  "error: no proposition that formalizes these criteria uses the type of the term b, to which they refer: MISS_001.d, MISS_001.c",
  "error: a.lean:3: `implements` names MISS_001.d, which a spec formalizes, but `follows` names no definition that it lets the code follow: name the one that the code corresponds to, or a criterion at tested when the specs do not cover the code"]

-- The check passes only when it finds nothing.
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
#guard ({} : Result).isOk && !({ criteria := #[missingCrit `b .tested] } : Result).isOk &&
  !({ terms := #[missingGlossary[0]!] } : Result).isOk &&
  !({ definitions := #[{ term := `a, decl := `Spec.a }] } : Result).isOk &&
  !({ unreferenced := #[missingGlossary[0]!] } : Result).isOk &&
  !({ repeated := #[(missingGlossary[0]!, #[`Spec.A, `Spec.A])] } : Result).isOk &&
  !({ untyped := #[(missingGlossary[0]!, #[missingCrit `d .proved])] } : Result).isOk &&
  !({ unused := #[(missingGlossary[0]!, #[missingCrit `d .proved])] } : Result).isOk &&
  !({ unfollowing := #[({ file := "a.lean", line := 3 }, missingCrit `d .proved)] } : Result).isOk
