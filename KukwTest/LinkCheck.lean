module

public import Kukw.TraceLink
public import Kukw.LinkCheck
meta import Kukw.LinkCheck

/-!
Tests for `Kukw.LinkCheck`.
The area and the requirements are fictional.
-/

open Kukw Kukw.LinkCheck

/-- A fictional area for tests. -/
requirement_area COVER

/-- The system shall do two things, one of them formalized. -/
requirement COVER_001 where
  title := "Two things"
  formalLevel := .proved
  acceptance
    /-- The first thing holds. -/
    criterion first formalized
      shall "do what it states"
    /-- The second thing is done. -/
    criterion second tested "what is done is at the boundary of the model"
      shall "do what it states"
    /-- The third thing holds. -/
    criterion third formalized
      shall "do what it states"

/-- The system shall do something that is not formalized. -/
requirement COVER_002 where
  title := "Not formalized"
  formalLevel := .none
  acceptance
    /-- Something is done. -/
    criterion it_is_done
      shall "do what it states"

/-- A theorem proved by hand. -/
public theorem cover_first : True := trivial
formalizes COVER_001.first as True with cover_first

/-- A file of the tests that links to the criterion marked `tested`. -/
meta def testFile : TraceCommentCheck.CodeFile :=
  { path := "Test.lean", lineComment := "--", text := "-- kukw: tests COVER_001.second\n" }

-- The criterion marked `formalized` that no spec links to is reported; the
-- criteria marked `tested` or not marked are not, as linked by no spec. The
-- report of the comments follows.
-- kukw: tests TRACE_003.reported; checks CriterionLinks.mem_unlinked, CriterionLinks.not_mem_unlinked_of_tested
run_cmd do
  let result := check (← Lean.getEnv) (some #[testFile])
  unless result.unlinked.map (·.fullName) == #[`COVER_001.third] && result.formalizedCount == 2 do
    Lean.throwError m!"unexpected result: {repr result}"
  unless result.report == "Checked the links to 2 criteria marked formalized.\nerror: COVER_001.third is marked formalized, but no spec links to it with `formalizes`\nChecked 1 trace link comment in 1 file, and the tests of 1 criterion marked tested.\n" do
    Lean.throwError m!"unexpected report:\n{result.report}"

-- The check fails when the check of the comments reports something, and
-- passes only when neither reports anything.
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
run_cmd do
  let env ← Lean.getEnv
  let withoutTest := check env (some #[])
  unless !withoutTest.isOk && withoutTest.comments.problems == #[.untested `COVER_001.second] do
    Lean.throwError m!"unexpected result: {repr withoutTest}"
  let notConfigured := check env none
  unless !notConfigured.isOk && notConfigured.comments.problems == #[.untested `COVER_001.second] do
    Lean.throwError m!"unexpected result: {repr notConfigured}"

-- The decision, checked with representative values.
-- kukw: tests TRACE_003.reported; checks CriterionLinks.mem_unlinked
#guard unlinkedCriteria #[COVER_001.first, COVER_001.third] (.ofList [`COVER_001.first]) == #[COVER_001.third]
-- kukw: tests TRACE_003.reported; checks CriterionLinks.unlinked_eq_nil
#guard unlinkedCriteria #[COVER_001.first, COVER_001.third] (.ofList [`COVER_001.first, `COVER_001.third]) == #[]
-- kukw: tests TRACE_003.reported; checks CriterionLinks.not_mem_unlinked_of_tested
#guard unlinkedCriteria #[COVER_001.second, COVER_002.it_is_done] {} == #[]
#guard (({ comments := { fileCount := some 0 } } : Result).report) ==
  "Checked the links to 0 criteria marked formalized.\nChecked 0 trace link comments in 0 files, and the tests of 0 criteria marked tested.\nNo problems found.\n"
#guard (({ formalizedCount := 1, comments := { fileCount := some 0 } } : Result).report) ==
  "Checked the links to 1 criterion marked formalized.\nChecked 0 trace link comments in 0 files, and the tests of 0 criteria marked tested.\nNo problems found.\n"
-- kukw: tests TRACE_003.exit_status, TRACE_005.exit_status
#guard !({ comments := { problems := #[.untested `COVER_001.second] } } : Result).isOk &&
  !({ unlinked := #[COVER_001.third] } : Result).isOk && ({} : Result).isOk
