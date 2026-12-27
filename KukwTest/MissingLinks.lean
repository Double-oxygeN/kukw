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
    repeated := #[(missingGlossary[1]!, #[`Spec.B, `Spec.B'])], untyped := #[(missingGlossary[0]!, #[missingCrit `d .proved, missingCrit `c .modelChecked])] } : Result).lines == #[
  "Checked the implementation of 4 criteria and 1 term.",
  "error: MISS_001.b has no implementation: no comment names it with `implements`",
  "error: the term a has no implementation: no comment names it with `implements`",
  "error: Spec.a is linked to the term a, but no implementation follows it with `follows`",
  "error: no acceptance criterion refers to the term a",
  "error: the term b is linked more than once, to Spec.B, Spec.B': one type represents a term in all specs",
  "error: no spec links a type to the term a with `formalizes`, but criteria at modelChecked or proved refer to it: MISS_001.d, MISS_001.c"]

-- The check passes only when it finds nothing.
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
#guard ({} : Result).isOk && !({ criteria := #[missingCrit `b .tested] } : Result).isOk &&
  !({ terms := #[missingGlossary[0]!] } : Result).isOk &&
  !({ definitions := #[{ term := `a, decl := `Spec.a }] } : Result).isOk &&
  !({ unreferenced := #[missingGlossary[0]!] } : Result).isOk &&
  !({ repeated := #[(missingGlossary[0]!, #[`Spec.A, `Spec.A])] } : Result).isOk &&
  !({ untyped := #[(missingGlossary[0]!, #[missingCrit `d .proved])] } : Result).isOk
