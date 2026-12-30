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

/-! ## Declarations that no implementation follows -/

-- A comment that follows a declaration follows it for every link of it to a term, also
-- when there are several, which `formalizes` rejects. A name after `checks` does not
-- count, and neither does a comment of a wrong form.
-- kukw: tests TRACE_007.unfollowed_declaration; checks MissingLinks.mem_unfollowedDeclarations, MissingLinks.mem_followedBy
#guard (unfollowedDeclarations #[{ term := `a, decl := `Spec.a }, { term := `b, decl := `Spec.a }, { term := `b, decl := `Spec.b },
      { term := `c, decl := `Spec.c }]
    (missingComments ["-- kukw: follows Spec.a", "-- kukw: tests MISS_001.b; checks Spec.b",
      "-- kukw: follows Spec.c, Spec.gone", "-- kukw: follows Spec.b,"])).map (fun l => (l.term, l.decl)) == #[(`b, `Spec.b)]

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

/-! ## The declarations of terms -/

-- A term with more than one link is reported with all its declarations, also when both
-- links name the same declaration.
-- kukw: tests TRACE_007.several_declarations; checks MissingLinks.mem_severalDeclarations, MissingLinks.mem_linkedDeclarations
#guard (severalDeclarations missingGlossary #[{ term := `b, decl := `Spec.B }, { term := `a, decl := `Spec.A }, { term := `b, decl := `Spec.B' },
      { term := `c, decl := `Spec.C }, { term := `c, decl := `Spec.C }]).map (fun (t, decls) => (t.name, decls)) ==
    #[(`b, #[`Spec.B, `Spec.B']), (`c, #[`Spec.C, `Spec.C])]
-- kukw: tests TRACE_007.several_declarations; checks MissingLinks.mem_severalDeclarations
#guard (severalDeclarations missingGlossary #[]).isEmpty

/-- Criteria at every verification level that refer to `c`, whose definition refers to `b`, and one at `proved` that also refers to `a`. -/
meta def referringCriteria : Array Criterion :=
  let useC : TermText := { parts := [.text "use ", .term `c] }
  #[missingCrit `p .untested useC, missingCrit `q .tested useC, missingCrit `r .modelChecked useC, missingCrit `s .proved useC,
    { missingCrit `t .proved with pattern := {
        state := some { parts := [.term `a, .text " holds"] }, response := { parts := [.text "use ", .term `c, .term `c] } } }]

-- A criterion at `modelChecked` or `proved` needs a declaration for each term that one
-- of its slots refers to, but not for one that only a definition refers to.
-- kukw: tests TRACE_007.unrepresented_term, VIEW_001.missing_links; checks MissingLinks.mem_unrepresentedTerms, MissingLinks.mem_formalCriteria
#guard (unrepresentedTerms missingGlossary #[] referringCriteria).map (fun (t, cs) => (t.name, cs.map (·.name))) ==
    #[(`a, #[`t]), (`c, #[`r, `s, `t])]
-- A link of any spec is enough, and a criterion below these levels needs none.
-- kukw: tests TRACE_007.unrepresented_term, VIEW_001.missing_links; checks MissingLinks.mem_unrepresentedTerms, MissingLinks.mem_formalCriteria
#guard (unrepresentedTerms missingGlossary #[{ term := `c, decl := `Spec.C }] referringCriteria).map (·.1.name) == #[`a] &&
  (unrepresentedTerms missingGlossary #[] (referringCriteria.extract 0 2)).isEmpty

/-! ## The use of the declarations -/

/-- A link of the declaration `decl` to the criterion `name`, whose claim names `names`. -/
meta def claim (name decl : Name) (linked : Linked) (names : Array Name := #[]) : TraceLink :=
  { requirementId := `MISS_001, criterion := `MISS_001 ++ name, decl, linked, names }

/-- The names in the types of fictional declarations: `Spec.field` is a field of the type `Spec.A`. -/
meta def signature : Name → Array Name
  | `Spec.field => #[`Spec.S, `Spec.A]
  | _ => #[]

-- The claims of a criterion at `proved` are those of theorems and temporal
-- properties, and those of one at `modelChecked` those of properties.
-- kukw: tests TRACE_007.declaration_use, TRACE_007.unused_declaration; checks MissingLinks.mem_claimsOf
#guard
  let links := #[claim `d `thm .theorem, claim `d `about .modelTheorem, claim `d `prop (.property #[]), claim `d `always (.temporal #[] #[]),
    claim `d `act .modelDeclaration, claim `c `thm .theorem, claim `c `prop (.property #[]), claim `c `act .modelDeclaration,
    claim `b `prop (.property #[]), claim `b `thm .theorem]
  missingCriteria.map (fun c => (claimsOf links c).map (·.decl)) == #[#[], #[], #[`prop], #[`thm, `about, `always]]

-- A claim uses a declaration that it names, or that occurs in the type of what it names.
-- kukw: tests TRACE_007.declaration_use; checks MissingLinks.uses_iff
#guard uses signature (claim `d `thm .theorem #[`Spec.A]) `Spec.A && uses signature (claim `d `thm .theorem #[`Spec.field]) `Spec.A &&
  !uses signature (claim `d `thm .theorem #[`Spec.S]) `Spec.A && !uses signature (claim `d `thm .theorem) `Spec.A

-- `s` and `t` refer to `c`, and `t` also to `a`, in a condition. One claim that uses
-- the declaration is enough. A criterion without a claim is not reported, such as `r`, and
-- neither is a term without a declaration.
-- kukw: tests TRACE_007.unused_declaration, VIEW_001.missing_links; checks MissingLinks.mem_unusedDeclarations, MissingLinks.mem_unusingCriteria
#guard
  let terms : Array TermLink := #[{ term := `a, decl := `Spec.A }, { term := `c, decl := `Spec.C }]
  let unused (terms : Array TermLink) (links : Array TraceLink) :=
    (unusedDeclarations signature missingGlossary terms referringCriteria links).map fun (t, cs) => (t.name, cs.map (·.name))
  let other := claim `s `other .theorem #[`Spec.S]
  unused terms #[other, claim `t `thm .theorem #[`Spec.C]] == #[(`a, #[`t]), (`c, #[`s])] &&
    unused terms #[other, claim `s `thm .theorem #[`Spec.C], claim `t `thm .theorem #[`Spec.field, `Spec.C]] == #[] &&
    unused terms #[claim `r `prop (.property #[]) #[`Spec.S], claim `q `thm .theorem] == #[(`c, #[`r])] &&
    unused terms #[claim `r `act .modelDeclaration] == #[] && unused #[] #[other] == #[]

/-! ## Criteria without an implementation -/

/-- What the link `link` lets code follow: `shows`, which show that its criterion is implemented, and `others`. -/
meta def following (link : TraceLink) (shows : List Name) (others : List Name := []) : FollowedDeclarations.Followable :=
  { link, all := .ofList (shows ++ others), shows := .ofList shows }

/-- Links with what they let code follow: `d` has two claims, and `c` one and an action; `a` has none, and `b`, at `tested`, a theorem. -/
meta def followableLinks : Array FollowedDeclarations.Followable := #[
  following (claim `d `thm .theorem) [`Spec.size] [`Spec.helper], following (claim `d `always (.temporal #[] #[])) [`Spec.act, `Spec.set],
  following (claim `c `prop (.property #[])) [`Spec.act], following (claim `c `act .modelDeclaration) [`Spec.other],
  following (claim `b `thm .theorem) [`Spec.shown]]

/-- The criteria that lack an implementation with the comments `lines`. -/
meta def unimplemented (lines : List String) : Array Name :=
  (missingImplementations followableLinks missingCriteria (missingComments lines)).map (·.name)

-- Only a criterion at `modelChecked` or `proved` needs an implementation. One declaration
-- that shows it for one of the links to it is enough, but not a helper that its claims
-- name only through others. A test follows nothing.
-- kukw: tests TRACE_007.missing_implementation, VIEW_001.missing_links; checks MissingLinks.mem_missingImplementations, MissingLinks.level_of_claimsOf
#guard unimplemented [] == #[`c, `d] && unimplemented ["-- kukw: follows Spec.size"] == #[`c] &&
  unimplemented ["-- kukw: follows Spec.gone, Spec.set"] == #[`c] && unimplemented ["-- kukw: follows Spec.act"] == #[] &&
  unimplemented ["-- kukw: follows Spec.other"] == #[`d] && unimplemented ["-- kukw: follows Spec.helper"] == #[`c, `d] &&
  unimplemented ["-- kukw: tests MISS_001.d; checks Spec.size"] == #[`c, `d]
-- A criterion without a claim is not reported.
-- kukw: tests TRACE_007.missing_implementation; checks MissingLinks.mem_missingImplementations
#guard (missingImplementations #[following (claim `d `act .modelDeclaration) [`Spec.act]] missingCriteria #[]).isEmpty

/-! ## Comments of a wrong form -/

-- A comment of a wrong form names nothing.
-- kukw: tests TRACE_007.missing_implementation, TRACE_007.unfollowed_declaration, VIEW_001.malformed_comment; checks MissingLinks.missing_malformed, MissingLinks.followedBy_malformed
#guard
  let wrong := ["-- kukw: follows Spec.act; checks Spec.a", "-- kukw: follows Spec.a,"]
  unimplemented wrong == #[`c, `d] && (unfollowedDeclarations #[{ term := `a, decl := `Spec.a }] (missingComments wrong)).size == 1

/-! ## The report -/

-- kukw: tests TRACE_007.report
#guard ({
    criterionCount := 4, termCount := 1, criteria := #[missingCrit `d .proved, missingCrit `c .modelChecked]
    unfollowed := #[{ term := `a, decl := `Spec.a }], unreferenced := #[missingGlossary[0]!]
    repeated := #[(missingGlossary[1]!, #[`Spec.B, `Spec.B'])], unrepresented := #[(missingGlossary[0]!, #[missingCrit `d .proved, missingCrit `c .modelChecked])]
    unused := #[(missingGlossary[1]!, #[missingCrit `d .proved, missingCrit `c .modelChecked])] } : Result).lines == #[
  "Checked the implementation of 4 criteria at modelChecked or proved and of 1 term with a declaration.",
  "error: MISS_001.d is at proved, but no implementation follows a predicate, a function or an action that its propositions write, or an action of a model whose property writes none, with `follows`",
  "error: MISS_001.c is at modelChecked, but no implementation follows a predicate, a function or an action that its propositions write, or an action of a model whose property writes none, with `follows`",
  "error: Spec.a is linked to the term a, but no implementation follows it with `follows`",
  "error: no acceptance criterion refers to the term a",
  "error: the term b is linked more than once, to Spec.B, Spec.B': one declaration represents a term in all specs",
  "error: no spec links a declaration to the term a with `formalizes`, but criteria at modelChecked or proved refer to it: MISS_001.d, MISS_001.c",
  "error: no proposition that formalizes these criteria uses the declaration of the term b, to which they refer: MISS_001.d, MISS_001.c; a criterion may speak of another concept than the term, which needs a term of its own"]

-- The check passes only when it finds nothing.
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
#guard ({} : Result).isOk && !({ criteria := #[missingCrit `d .proved] } : Result).isOk &&
  !({ unfollowed := #[{ term := `a, decl := `Spec.a }] } : Result).isOk &&
  !({ unreferenced := #[missingGlossary[0]!] } : Result).isOk &&
  !({ repeated := #[(missingGlossary[0]!, #[`Spec.A, `Spec.A])] } : Result).isOk &&
  !({ unrepresented := #[(missingGlossary[0]!, #[missingCrit `d .proved])] } : Result).isOk &&
  !({ unused := #[(missingGlossary[0]!, #[missingCrit `d .proved])] } : Result).isOk
