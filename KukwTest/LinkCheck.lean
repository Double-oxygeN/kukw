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
    /-- The second thing is done. -/
    criterion second tested "what is done is at the boundary of the model"
    /-- The third thing holds. -/
    criterion third formalized

/-- The system shall do something that is not formalized. -/
requirement COVER_002 where
  title := "Not formalized"
  formalLevel := .none
  acceptance
    /-- Something is done. -/
    criterion it_is_done

/-- A theorem proved by hand. -/
public theorem cover_first : True := trivial
formalizes COVER_001.first as True with cover_first

-- The criterion marked `formalized` that no spec links to is reported; the
-- criteria marked `tested` or not marked are not.
-- kukw: tests TRACE_003.reported, TRACE_003.tested_not_checked; checks CriterionLinks.mem_unlinked, CriterionLinks.not_mem_unlinked_of_tested
run_cmd do
  let result := check (← Lean.getEnv)
  unless result.unlinked.map (·.fullName) == #[`COVER_001.third] && result.formalizedCount == 2 do
    Lean.throwError m!"unexpected result: {repr result}"
  unless result.report == "Checked the links to 2 criteria marked formalized.\nerror: COVER_001.third is marked formalized, but no spec links to it with `formalizes`\n" do
    Lean.throwError m!"unexpected report:\n{result.report}"

-- The decision, checked with representative values.
-- kukw: tests TRACE_003.reported; checks CriterionLinks.mem_unlinked
#guard unlinkedCriteria #[COVER_001.first, COVER_001.third] (.ofList [`COVER_001.first]) == #[COVER_001.third]
-- kukw: tests TRACE_003.reported; checks CriterionLinks.unlinked_eq_nil
#guard unlinkedCriteria #[COVER_001.first, COVER_001.third] (.ofList [`COVER_001.first, `COVER_001.third]) == #[]
-- kukw: tests TRACE_003.tested_not_checked; checks CriterionLinks.not_mem_unlinked_of_tested
#guard unlinkedCriteria #[COVER_001.second, COVER_002.it_is_done] {} == #[]
#guard (({} : Result).report) == "Checked the links to 0 criteria marked formalized.\nNo problems found.\n"
#guard (({ formalizedCount := 1 } : Result).report) == "Checked the links to 1 criterion marked formalized.\nNo problems found.\n"
