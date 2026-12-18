module

public import Kukw.TraceLink
public import Kukw.RequirementView
public import KukwTest.TraceLink.Imported
meta import Kukw.RequirementView

/-!
Tests for `Kukw.RequirementView`.
The area and the requirements are fictional.
-/

open Kukw Kukw.RequirementView

/-- A fictional area for tests. -/
requirement_area SHOW

/-- The system shall do three things. -/
requirement SHOW_001 where
  title := "Three things"
  formalLevel := .proved
  acceptance
    /-- The first thing holds. -/
    criterion first formalized
      where "the first feature is included"
      while "the system is on"
      when "the first thing is asked for"
      shall "do the first thing"
    /-- The second thing is done. -/
    criterion second tested "what is done is at the boundary of the model"
      if "the second thing goes wrong"
      shall "report it"
    /-- The third thing holds. -/
    criterion third formalized
      shall "do the third thing"

/-- The system shall do something that is not formalized. -/
requirement SHOW_002 where
  title := "Not formalized"
  formalLevel := .none
  acceptance
    /-- Something is done. -/
    criterion done
      while "システムが動いている"
      shall "何かをする"

/-- Replaced by SHOW_002. -/
withdrawn_requirement SHOW_003

/-- A theorem proved by hand. -/
public theorem show_first (n : Nat) : n + 0 = n := rfl
formalizes SHOW_001.first as ∀ n : Nat, n + 0 = n with show_first
formalizes SHOW_001.first as ∀ n : Nat, n < n + 1 with importedLtSucc

/--
The comments of the implementation and the tests, read from one file. Each line
of the file is a string of its own, so that `kukw check-links`, which reads the
lines of this file that start with `--`, does not read them.
-/
meta def comments : Array TraceCommentCheck.Comment :=
  TraceCommentCheck.read "Test.lean" "--" <| "\n".intercalate [
    "-- kukw: implements SHOW_001; follows Spec.one, Spec.two",
    "-- kukw: tests SHOW_001.second, SHOW_002.done; checks Spec.three, Spec.missing",
    "-- kukw: implements SHOW_001",
    "-- kukw: tests SHOW_001.second extra",
    "-- kukw: tests SHOW_009.none"]

/-! ## The arguments -/

-- kukw: tests VIEW_001.accepts_arguments
#guard Arguments.parse ["SHOW_001"] == some { ids := #[`SHOW_001] }
-- kukw: tests VIEW_001.accepts_arguments
#guard Arguments.parse ["--color", "SHOW_002", "SHOW_001"] == some { ids := #[`SHOW_002, `SHOW_001], color := some true }
-- kukw: tests VIEW_001.accepts_arguments
#guard Arguments.parse ["--all", "--no-color"] == some { all := true, color := some false }
-- An option given more than once counts once.
-- kukw: tests VIEW_001.accepts_arguments
#guard Arguments.parse ["--all", "--color", "--all", "--color"] == some { all := true, color := some true }
-- kukw: tests VIEW_001.accepts_arguments
#guard Arguments.parse ["--no-color", "SHOW_001", "--no-color"] == some { ids := #[`SHOW_001], color := some false }
-- kukw: tests VIEW_001.rejects_other_arguments
#guard [[], ["--color"], ["--all", "SHOW_001"], ["--all", "--all", "SHOW_001"], ["SHOW_001", "--color", "--no-color"],
  ["SHOW_001", "--no-color", "--color", "--no-color"], ["SHOW"], ["SHOW_001.first"], ["SHOW_0001"], ["show_001"], ["--verbose", "SHOW_001"]].all
  (Arguments.parse · == none)

/-! ## Which requirements are shown -/

-- kukw: tests VIEW_001.given_requirements; checks RequirementView.selectGiven_eq_ok, RequirementView.mem_firstOccurrences, RequirementView.nodup_firstOccurrences, RequirementView.pairwise_firstOccurrences
#guard selectGiven (.ofList [`A_001, `A_002, `B_001]) #[`B_001, `A_001, `B_001, `A_002, `A_001] == .ok #[`B_001, `A_001, `A_002]
-- kukw: tests VIEW_001.undeclared_id; checks RequirementView.selectGiven_eq_error
#guard selectGiven (.ofList [`A_001]) #[`A_009, `A_001, `B_001, `A_009] == .error #[`A_009, `B_001]

-- kukw: tests VIEW_001.all_requirements; checks RequirementView.selectAll_perm, RequirementView.selectAll_pairwise
#guard selectAll #[`B_001, `A_1000, `AB_001, `A_999, `A_002] == #[`A_002, `A_999, `A_1000, `AB_001, `B_001]

/-! ## Which links are shown -/

-- kukw: tests VIEW_001.spec_links; checks RequirementView.mem_specLinks
run_cmd do
  let links := traceLinks (← Lean.getEnv)
  let shown := (specLinks links `SHOW_001.first).map (·.decl)
  unless shown == #[`show_first, `importedLtSucc] && (specLinks links `SHOW_001.third).isEmpty do
    Lean.throwError m!"unexpected links: {shown}"

-- kukw: tests VIEW_001.test_links; checks RequirementView.mem_testComments
#guard (testComments comments `SHOW_001.second).map (fun (loc, ds) => (loc.line, ds)) == #[(2, #[`Spec.three, `Spec.missing])]
-- kukw: tests VIEW_001.test_links; checks RequirementView.mem_testComments
#guard (testComments comments `SHOW_001.first).isEmpty
-- kukw: tests VIEW_001.implementation_links; checks RequirementView.mem_implementationComments
#guard (implementationComments comments `SHOW_001).map (fun (loc, ds) => (loc.line, ds)) == #[(1, #[`Spec.one, `Spec.two]), (3, #[])]
-- kukw: tests VIEW_001.implementation_links; checks RequirementView.mem_implementationComments
#guard (implementationComments comments `SHOW_002).isEmpty

-- The comment on line 4 has a wrong form: it is neither shown nor reported.
-- kukw: tests VIEW_001.malformed_comment; checks RequirementView.testComments_malformed, RequirementView.implementationComments_malformed, RequirementView.missing_malformed
#guard comments.size == 5 && (comments[3]!.read matches .error _) &&
  testComments comments `SHOW_001.second == testComments (comments.eraseIdx! 3) `SHOW_001.second &&
  implementationComments comments `SHOW_001 == implementationComments (comments.eraseIdx! 3) `SHOW_001

-- The criteria marked `formalized` that no spec links to, and those marked
-- `tested` that no well-formed `tests` comment names, are missing a link, as
-- `kukw check-links` finds them.
-- A comment of a wrong form changes none of them.
-- kukw: tests VIEW_001.missing_links; checks RequirementView.mem_missing, RequirementView.mem_missing_of_tested
-- kukw: tests VIEW_001.malformed_comment; checks RequirementView.missing_malformed
run_cmd do
  let env ← Lean.getEnv
  let criteria := (Kukw.criteria env).filter (·.requirementId.toString.startsWith "SHOW_")
  let links := traceLinks env
  let names (set : Lean.NameSet) := (set.toList.map toString).toArray.qsort (· < ·)
  unless names (missing criteria links comments) == #["SHOW_001.third"] do
    Lean.throwError m!"unexpected missing links: {names (missing criteria links comments)}"
  unless names (missing criteria links #[]) == #["SHOW_001.second", "SHOW_001.third"] do
    Lean.throwError m!"unexpected missing links: {names (missing criteria links #[])}"
  unless names (missing criteria links (comments.eraseIdx! 3)) == names (missing criteria links comments) do
    Lean.throwError m!"a comment of a wrong form changes the missing links"

/-! ## The text -/

-- kukw: tests VIEW_001.pattern_sentence
#guard patternSentence SHOW_001.first.pattern ==
  "WHERE the first feature is included, WHILE the system is on, WHEN the first thing is asked for, THE SYSTEM SHALL do the first thing"
-- kukw: tests VIEW_001.pattern_sentence
#guard patternSentence SHOW_001.second.pattern == "IF the second thing goes wrong, THEN THE SYSTEM SHALL report it"
-- kukw: tests VIEW_001.pattern_sentence
#guard patternSentence SHOW_001.third.pattern == "THE SYSTEM SHALL do the third thing"
-- kukw: tests VIEW_001.pattern_sentence
#guard patternSentence SHOW_002.done.pattern == "WHILE システムが動いている, THE SYSTEM SHALL 何かをする"
-- The keywords and the subject are written apart from the slots, such as in cyan.
-- kukw: tests VIEW_001.pattern_sentence
#guard patternSentence SHOW_001.second.pattern (s!"<{·}>") == "<IF> the second thing goes wrong, <THEN THE SYSTEM SHALL> report it"
-- kukw: tests VIEW_001.pattern_sentence
#guard patternSentence SHOW_001.first.pattern (s!"<{·}>") ==
  "<WHERE> the first feature is included, <WHILE> the system is on, <WHEN> the first thing is asked for, <THE SYSTEM SHALL> do the first thing"

/-- What is shown of the fictional requirements, in the order given. -/
meta def shownText (color : Bool) (commentsRead : Bool) : Lean.Elab.Command.CommandElabM String := do
  let shown ← Lean.Elab.Command.liftCoreM <| entries (← Lean.getEnv) #[`SHOW_001, `SHOW_003, `SHOW_002] comments
  return render color commentsRead shown

/-- The text that is expected for the fictional requirements, without colors. -/
meta def expected : String := "\
SHOW_001: Three things
  Formal level: proved
  Criteria: 2 formalized, 1 tested
  Missing links: 1

  The system shall do three things.

  Implemented at:
    Test.lean:1; follows Spec.one, Spec.two
    Test.lean:3

  SHOW_001.first: formalized
    The first thing holds.
    WHERE the first feature is included, WHILE the system is on, WHEN the first thing is asked for, THE SYSTEM SHALL do the first thing
    Formalized by:
      show_first
        A theorem proved by hand.
        ∀ n : Nat, n + 0 = n
      importedLtSucc, in KukwTest.TraceLink.Imported
        ∀ n : Nat, n < n + 1

  SHOW_001.second: tested (what is done is at the boundary of the model)
    The second thing is done.
    IF the second thing goes wrong, THEN THE SYSTEM SHALL report it
    Tested at:
      Test.lean:2; checks Spec.three, Spec.missing

  SHOW_001.third: formalized
    The third thing holds.
    THE SYSTEM SHALL do the third thing
    Missing: no spec links to it with `formalizes`

SHOW_003: withdrawn
  Replaced by SHOW_002.

SHOW_002: Not formalized
  Formal level: none
  Criteria: 1 not marked
  Missing links: 0

  The system shall do something that is not formalized.

  Implemented at: nothing

  SHOW_002.done: not marked
    Something is done.
    WHILE システムが動いている, THE SYSTEM SHALL 何かをする
    Tested at:
      Test.lean:2; checks Spec.three, Spec.missing
"

-- Each requirement is shown with its summary, and each criterion with its
-- pattern, its mark and its links; each linked declaration with its doc
-- comment, its module and what the spec writes; a withdrawn requirement with
-- its reason. Long lines are not wrapped. While a module is elaborated, the doc
-- comments of imported declarations are not loaded, so the theorem of another
-- module is shown without its doc comment here; `scripts/test-show-requirements.py`
-- checks it with the command.
-- kukw: tests VIEW_001.summary, VIEW_001.criterion_shown, VIEW_001.formal_definitions, VIEW_001.withdrawn, VIEW_001.not_wrapped, VIEW_001.missing_links, VIEW_001.spec_links, VIEW_001.test_links, VIEW_001.implementation_links
run_cmd do
  let text ← shownText false true
  unless text == expected do
    Lean.throwError m!"unexpected text:\n{text}"

-- Without comments read, the text says so first.
-- kukw: tests VIEW_001.not_configured
run_cmd do
  let text ← shownText false false
  unless text == "Read no trace link comments, because kukw.config.toml sets no `code`.\n\n" ++ expected do
    Lean.throwError m!"unexpected text:\n{text}"

-- With colors, the text is the same, with ANSI escape sequences around some of it.
-- kukw: tests VIEW_001.color_option, VIEW_001.no_color_option, VIEW_001.pattern_sentence
run_cmd do
  let text ← shownText true true
  unless text.contains '\x1b' && text.startsWith "\x1b[1mSHOW_001: Three things\x1b[0m\n" do
    Lean.throwError m!"the text has no colors:\n{text}"
  -- The keywords of the patterns are in cyan, the labels in bold, and what is
  -- missing in red, with its label in bold.
  let parts := [
    "\x1b[36mWHERE\x1b[0m the first feature is included, \x1b[36mWHILE\x1b[0m the system is on",
    "\x1b[36mIF\x1b[0m the second thing goes wrong, \x1b[36mTHEN THE SYSTEM SHALL\x1b[0m report it",
    "  \x1b[1mFormal level:\x1b[0m proved\n",
    "  \x1b[1mCriteria:\x1b[0m 2 formalized, 1 tested\n",
    "  \x1b[1;31mMissing links:\x1b[0m \x1b[31m1\x1b[0m\n",
    "  \x1b[1mMissing links:\x1b[0m 0\n",
    "  \x1b[1mImplemented at:\x1b[0m\n",
    "  \x1b[1mImplemented at:\x1b[0m nothing\n",
    "    \x1b[1mFormalized by:\x1b[0m\n",
    "    \x1b[1mTested at:\x1b[0m\n",
    "    \x1b[1;31mMissing:\x1b[0m \x1b[31mno spec links to it with `formalizes`\x1b[0m\n"]
  for part in parts do
    unless (text.splitOn part).length > 1 do
      Lean.throwError m!"the text with colors has no {repr part}:\n{text}"
  let plain := String.join ((text.splitOn "\x1b[").mapIdx fun i part =>
    if i == 0 then part else (part.dropWhile (· != 'm')).drop 1 |>.toString)
  unless plain == expected do
    Lean.throwError m!"the text with colors differs from the text without them:\n{plain}"
