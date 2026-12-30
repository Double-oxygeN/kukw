module

public import Veil
public import KukwTest.TraceLink
public import Kukw.TraceCommentCheck
meta import Kukw.TraceCommentCheck
meta import Veil

/-!
Tests for `Kukw.TraceCommentCheck`.

The functions are tested against the spec `TraceComments` in the formal base:
each test checks the claims of the theorems that its `kukw:` comment names
after `checks`, with representative values. The requirements, the criteria
and the declarations of the formal base are fictional, written as the check
sees them. Which declarations of an environment the check sees is tested with
the Veil model of `KukwTest.TraceLink`, and how `kukw check-links` reads the
files of a project and prints the report in `scripts/test-trace-comments.py`.

The texts of the files below are written as lists of lines in strings, so that
no line of this file that is not a trace link of its own starts with `--` and
`kukw:`.
-/

open Lean Elab Command Kukw Kukw.TraceCommentCheck

/-- The text of the lines `lines`. -/
meta def text (lines : List String) : String :=
  "\n".intercalate lines

/-- A criterion of a fictional requirement. -/
meta def crit (id name : Name) (level : VerificationLevel) : Criterion :=
  { requirementId := id, name, statement := "", pattern := { response := "do it" }, level }

/--
A fictional formal base: `REQ_001` with the criteria `a`, at `proved`, and `b`
and `c`, at `tested`; `REQ_003` with the criteria `d`, at `untested`, and `e`,
at `modelChecked`; the withdrawn `REQ_002`; and a theorem, a property of a Veil
model, a definition and an action, which the links to criteria let code follow, a
type, linked to a term, and a helper, which nothing lets code follow.
-/
meta def fb : FormalBase where
  requirements := .ofList [`REQ_001, `REQ_003]
  withdrawn := .ofList [`REQ_002]
  criteria := #[crit `REQ_001 `a .proved, crit `REQ_001 `b .tested,
    crit `REQ_001 `c .tested, crit `REQ_003 `d .untested, crit `REQ_003 `e .modelChecked]
  termDeclarations := .ofList [`Spec.Thing]
  followable := .ofList [`Spec.size, `Spec.act]
  declarations := (∅ : NameMap DeclarationKind)
    |>.insert `Spec.thm .theorem |>.insert `Spec.prop .property |>.insert `Spec.temporal .temporal
    |>.insert `Spec.Thing .other |>.insert `Spec.helper .other |>.insert `Spec.size .other |>.insert `Spec.act .other

/-- What the check reports for the lines `lines` of the file `a.lean`, whose line comment is `--`. -/
meta def check (lines : List String) : Array Problem :=
  problems fb (read "a.lean" "--" (text lines))

/-- The location of the line `line` of `a.lean`. -/
meta def at_ (line : Nat) : Location := { file := "a.lean", line }

/-! ## Reading the comments -/

-- A line whose text, after leading whitespace, starts with the line comment is
-- read; the rest of it is a trace link when it starts with the marker.
-- kukw: tests TRACE_005.reads_comments
#guard (read "a.lean" "--" (text [
    "-- kukw: follows Spec.size",
    "  -- kukw: tests REQ_001.b",
    "def f := 1 -- kukw: follows Spec.gone",
    "-- An ordinary comment.",
    "\t--kukw: follows Spec.act",
    "",
    "-- kukw: follows Spec.Thing\r"])).map (fun c => (c.loc.line, c.range.last, c.read matches .ok _)) ==
  #[(1, 5, true), (2, 4, true), (5, 5, true), (7, 7, true)]

-- A line of a string or of a block comment is read too, and a line comment of
-- another language is not.
-- kukw: tests TRACE_005.reads_comments
#guard (read "a.lean" "--" (text [
    "/-",
    "-- kukw: follows Spec.size",
    "-/",
    "def s := \"",
    "-- kukw: tests REQ_001.b",
    "\"",
    "# kukw: follows Spec.gone"])).map (·.loc.line) == #[2, 5]

-- The line comment of the file decides which lines are read.
-- kukw: tests TRACE_005.reads_comments
#guard (read "s.py" "#" (text [
    "#!/usr/bin/env python3",
    "# kukw: tests REQ_001.b",
    "-- kukw: follows Spec.size",
    "x = 1  # kukw: follows Spec.gone"])).map (·.loc) == #[{ file := "s.py", line := 2 }]

-- A trace link of a wrong form is read with its error.
-- kukw: tests TRACE_005.reads_comments
#guard (read "a.lean" "--" "-- kukw: follow Spec.size").map (·.read matches .error _) == #[true]

/-! ## The check -/

-- kukw: tests TRACE_005.malformed, TRACE_005.nothing_else; checks TraceComments.malformed_mem_problems, TraceComments.mem_problems, TraceComments.mem_commentProblems
#guard check ["-- kukw: follow Spec.size", "-- kukw: tests REQ_001.b"] ==
  #[.malformed (at_ 1) "malformed trace link comment: unknown kind `follow`: expected `follows`, `tests` or `end`",
    .missingTest `REQ_001.c]

-- A criterion that is not declared, of a requirement that is declared or not,
-- and a criterion of a withdrawn requirement.
-- kukw: tests TRACE_005.criterion_resolved, TRACE_005.nothing_else; checks TraceComments.undeclaredCriterion_mem_problems, TraceComments.withdrawnCriterion_mem_problems, TraceComments.mem_criterionProblems
#guard check ["-- kukw: tests REQ_001.b, REQ_001.c, REQ_001.x, REQ_009.b, REQ_002.b, REQ_003.d"] ==
  #[.undeclaredCriterion (at_ 1) `REQ_001.x, .undeclaredCriterion (at_ 1) `REQ_009.b,
    .withdrawnCriterion (at_ 1) `REQ_002.b]

-- kukw: tests TRACE_005.declaration_resolved, TRACE_005.nothing_else; checks TraceComments.unknownDeclaration_mem_problems, TraceComments.mem_declarationProblems
#guard check ["-- kukw: tests REQ_001.b, REQ_001.c; checks Spec.thm, Spec.missing",
    "-- kukw: follows Spec.Thing, Spec.other, Kukw.traceLinks"] ==
  #[.unknownDeclaration (at_ 1) "checks" `Spec.missing, .unknownDeclaration (at_ 2) "follows" `Spec.other,
    .unknownDeclaration (at_ 2) "follows" `Kukw.traceLinks]

-- `checks` names a theorem or a property, also one that is linked to something
-- else than the criteria that the test checks.
-- kukw: tests TRACE_005.checks_proposition, TRACE_005.nothing_else; checks TraceComments.notProposition_mem_problems, TraceComments.mem_declarationProblems
#guard check ["-- kukw: tests REQ_001.b, REQ_001.c; checks Spec.thm, Spec.prop, Spec.Thing"] ==
  #[.notProposition (at_ 1) `Spec.Thing]

-- `follows` names a declaration that a link to a criterion lets code follow, or a
-- declaration that is linked to a term: no helper, no theorem and no property. A declaration that
-- does not exist is reported once.
-- kukw: tests TRACE_005.follows_linked, TRACE_005.nothing_else; checks TraceComments.unlinkedDeclaration_mem_problems, TraceComments.mem_commentProblems, TraceComments.mem_followProblems
#guard check ["-- kukw: tests REQ_001.b, REQ_001.c", "-- kukw: follows Spec.size, Spec.helper, Spec.thm, Spec.prop, Spec.temporal",
    "-- kukw: follows Spec.Thing, Spec.helper", "-- kukw: follows Spec.missing"] ==
  #[.unlinkedDeclaration (at_ 2) `Spec.helper, .unlinkedDeclaration (at_ 2) `Spec.thm,
    .unlinkedDeclaration (at_ 2) `Spec.prop, .unlinkedDeclaration (at_ 2) `Spec.temporal,
    .unlinkedDeclaration (at_ 3) `Spec.helper, .unknownDeclaration (at_ 4) "follows" `Spec.missing]

-- Only a criterion at `tested` is reported for lack of a test, not one at
-- `untested`, `modelChecked` or `proved`. A `tests` comment of the right form
-- counts, also when a name after `checks` does not resolve; one of a wrong form,
-- and a `follows` comment, do not.
-- kukw: tests TRACE_005.missing_test, TRACE_005.nothing_else; checks TraceComments.missingTest_mem_problems, TraceComments.missingTest_not_mem_problems
#guard check [] == #[.missingTest `REQ_001.b, .missingTest `REQ_001.c]
-- kukw: tests TRACE_005.missing_test; checks TraceComments.missingTest_mem_problems, TraceComments.mem_testedBy
#guard check ["-- kukw: tests REQ_001.b; checks Spec.missing", "-- kukw: tests REQ_001.c,",
    "-- kukw: follows Spec.size"] ==
  #[.unknownDeclaration (at_ 1) "checks" `Spec.missing,
    .malformed (at_ 2) "malformed trace link comment: an empty reference after `tests` in `REQ_001.c,`",
    .missingTest `REQ_001.c]

-- A comment whose references and declarations all resolve is not reported,
-- and neither is a line that is not a trace link.
-- `kukw: end` names nothing, so nothing is reported for it here.
-- kukw: tests TRACE_005.nothing_else; checks TraceComments.commentProblems_follows_eq_nil, TraceComments.commentProblems_tests_eq_nil, TraceComments.problems_cons_of_read_none
#guard check ["-- kukw: follows Spec.act, Spec.size", "-- kukw: follows Spec.Thing, Spec.size",
    "-- kukw: tests REQ_001.a, REQ_001.b, REQ_003.d, REQ_003.e; checks Spec.prop",
    "-- kukw: tests REQ_001.c", "-- kukw: end", "-- see kukw: follows Spec.gone", "-- An ordinary comment."] == #[]

/-! ## The formal base of an environment -/

-- The name of the conjunction of the properties of a Veil model is Veil's.
#guard Kukw.veilInvariantsName == Veil.assembledInvariantsName

/-- A theorem of this module. An imported theorem whose proof is not exported is seen as an axiom here, but not in an environment that `kukw` imports. -/
public theorem localTheorem : True := trivial

-- A theorem, a property, a trusted invariant and a temporal property of a Veil
-- model of an imported module, of which the property and the trusted invariant are not told apart, an action of the model and a definition.
-- kukw: tests TRACE_005.reads_formal_base
run_cmd do
  let env := (← getEnv).setExporting false
  let kind (name : Name) : CommandElabM DeclarationKind := do
    let some info := env.find? name | throwError "{name} is not declared"
    return declarationKind env name info
  for (name, expected) in [(`localTheorem, DeclarationKind.theorem), (`LinkTest.single_leader, .property),
      (`TextTest.kept, .property), (`FormulaTest.flag_always, .temporal),
      (`LinkTest.elect, .other), (`Kukw.traceLinks, .other)] do
    unless (← kind name) == expected do
      throwError "{name} is seen as {repr (← kind name)}, not {repr expected}"

/-! ## The report -/

-- The report names the file and the line of each comment that it reports, and
-- the numbers of the comments, the files and the criteria at `tested`.
/-- What the check reports for comments of every kind of problem. -/
meta def everyProblem : Array Problem :=
  check ["-- kukw: follow Spec.size", "-- kukw: follows Spec.gone, Spec.helper",
    "-- kukw: tests REQ_001.x, REQ_002.b; checks Spec.Thing, Spec.missing", "-- kukw: follows Spec.size, Spec.Thing"]

-- kukw: tests TRACE_005.report
#guard ({ fileCount := some 2, commentCount := 4, testedCount := 2, problems := everyProblem } : Result).lines == #[
  "Checked 4 trace link comments in 2 files, and the tests of 2 criteria at tested.",
  "error: a.lean:1: malformed trace link comment: unknown kind `follow`: expected `follows`, `tests` or `end`",
  "error: a.lean:2: `follows` names Spec.gone, which is not a declaration of the formal base",
  "error: a.lean:2: `follows` names Spec.helper, which is neither linked to a term by a spec, nor a definition, a type, or an action or a component of a Veil model that a proposition of an acceptance criterion rests on",
  "error: a.lean:3: `tests` names REQ_001.x, which is not an acceptance criterion of a declared requirement",
  "error: a.lean:3: `tests` names REQ_002.b, whose requirement REQ_002 is withdrawn",
  "error: a.lean:3: `checks` names Spec.Thing, which is neither a theorem nor a property or a trusted invariant of a Veil model",
  "error: a.lean:3: `checks` names Spec.missing, which is not a declaration of the formal base",
  "error: REQ_001.b is at tested, but no test links to it with `tests`",
  "error: REQ_001.c is at tested, but no test links to it with `tests`"]

-- kukw: tests TRACE_005.report
#guard ({ fileCount := some 1, commentCount := 1, testedCount := 1 } : Result).lines ==
  #["Checked 1 trace link comment in 1 file, and the tests of 1 criterion at tested."]

-- kukw: tests PROJ_002.not_set_reported
#guard ({ testedCount := 0 } : Result).lines ==
  #["Read no trace link comments, because kukw.config.toml sets no `code`.",
    "Checked the tests of 0 criteria at tested."]
