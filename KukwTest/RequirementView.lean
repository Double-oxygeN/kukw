module

public import Veil
public import Kukw.TraceLink
public import Kukw.RequirementView
public import KukwTest.Requirement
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
  acceptance
    /-- The first thing holds. -/
    criterion first proved
      where "the first feature is included"
      while "the system is on"
      when "the first thing is asked for"
      shall "do the first thing"
    /-- The second thing is done. -/
    criterion second tested
      if "the second thing goes wrong"
      shall "report it"
    /-- The third thing holds. -/
    criterion third proved
      shall "do the third thing"

/-- The system shall do something that is not tested. -/
requirement SHOW_002 where
  title := "Not tested"
  acceptance
    /-- Something is done. -/
    criterion done untested
      while "システムが動いている"
      shall "何かをする"

/-- Replaced by SHOW_002. -/
withdrawn_requirement SHOW_003

/-- The system shall keep a flag. -/
requirement SHOW_004 where
  title := "A flag"
  acceptance
    /-- The flag is a Boolean. -/
    criterion boolean modelChecked
      shall "keep the flag a Boolean"
    /-- The flag is set. -/
    criterion set modelChecked
      shall "set the flag"

veil module ShowTest

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true
}

safety [flag_bool] flag = true ∨ flag = false

#gen_spec

formalizes SHOW_004.boolean with flag_bool, set_flag
formalizes SHOW_004.set with set_flag

end ShowTest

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
    "-- kukw: follows Spec.one, Spec.two",
    "def a := 1",
    "-- kukw: tests SHOW_001.second, SHOW_002.done; checks Spec.three, Spec.missing",
    "#guard a == 1",
    "#guard a != 2",
    "-- kukw: follows Spec.gone, Spec.two",
    "def b := 1",
    "-- kukw: tests SHOW_001.second extra",
    "#guard b == 1",
    "-- kukw: tests SHOW_009.none",
    "#guard b != 2",
    "-- kukw: follows Spec.B",
    "structure B where"]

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

-- kukw: tests VIEW_001.term_links; checks RequirementView.mem_termLinks
#guard (linksOfTerm #[{ term := `a, decl := `x }, { term := `b, decl := `y }, { term := `a, decl := `z }] `a).map (·.decl) == #[`x, `z]
-- kukw: tests VIEW_001.term_links; checks RequirementView.mem_termLinks
#guard (linksOfTerm #[{ term := `a, decl := `x }] `b).isEmpty

-- kukw: tests VIEW_001.test_links; checks RequirementView.testComments_ranges
#guard (testComments comments `SHOW_001.second).map (fun ((_, range), ds) => (range.first, range.last, ds)) == #[(3, 5, #[`Spec.three, `Spec.missing])]
-- kukw: tests VIEW_001.test_links; checks RequirementView.testComments_ranges
#guard (testComments comments `SHOW_001.first).isEmpty

/-- What the links to three criteria let code follow, and the words of their claims: `Spec.gone` and `Spec.B` do not show that `SHOW_001.first` is implemented, and nothing shows it for `SHOW_002.done`. -/
meta def followable : Array FollowedDeclarations.Followable :=
  let link (criterion decl : Lean.Name) : TraceLink := { requirementId := criterion.getPrefix, criterion, decl, linked := .theorem }
  #[{ link := link `SHOW_001.first `thm, all := .ofList [`Spec.one, `Spec.gone, `Spec.B], words := #[`Spec.B, `Spec.one], shows := .ofList [`Spec.one] },
    { link := link `SHOW_001.first `other, all := .ofList [`Spec.two], words := #[`Spec.two, `Spec.B, `Spec.other], shows := .ofList [`Spec.two] },
    { link := link `SHOW_001.third `thm, all := .ofList [`Spec.one, `Spec.gone], words := #[`Spec.gone], shows := .ofList [`Spec.gone] },
    { link := link `SHOW_002.done `thm, all := .ofList [`Spec.one], words := #[`Spec.one], shows := {} }]

-- A criterion is shown with each comment that names a declaration that shows that it is
-- implemented, once, with all the names of the comment, and not with one that names only
-- a helper or a type.
-- kukw: tests VIEW_001.implementation_links; checks RequirementView.implementationComments_ranges
#guard
  let shown (c : Lean.Name) := (implementationComments followable comments c).map fun ((_, range), ds) => (range.first, range.last, ds)
  shown `SHOW_001.first == #[(1, 2, #[`Spec.one, `Spec.two]), (6, 7, #[`Spec.gone, `Spec.two])] &&
    shown `SHOW_001.third == #[(6, 7, #[`Spec.gone, `Spec.two])] && shown `SHOW_002.done == #[] && shown `SHOW_001.second == #[]

/-- A link of a type to the term `b`. -/
meta def typeLinks : Array TermLink := #[{ term := `b, decl := `Spec.B }]

-- The words of a criterion are those of all its claims, each once, in the order in which
-- they are first written. A criterion below `modelChecked` has none, also when a theorem
-- is linked to it, and neither has a claim of another criterion.
-- kukw: tests VIEW_001.words, VIEW_001.words_shown; checks RequirementView.mem_words, RequirementView.nodup_words
#guard
  let criterion (requirementId name : Lean.Name) (level : VerificationLevel) : Criterion :=
    { requirementId, name, statement := "", pattern := { response := "do it" }, level }
  words followable (criterion `SHOW_001 `first .proved) == #[`Spec.B, `Spec.one, `Spec.two, `Spec.other] &&
    words followable (criterion `SHOW_001 `third .proved) == #[`Spec.gone] &&
    words followable (criterion `SHOW_002 `done .untested) == #[] && words followable (criterion `SHOW_001 `first .modelChecked) == #[]

-- A word has the term to which a link links it, if there is one.
-- kukw: tests VIEW_001.words; checks RequirementView.termOf_iff
#guard termOf typeLinks `Spec.B == some `b && termOf typeLinks `Spec.one == none && termOf #[] `Spec.B == none

-- A word is shown with each well-formed `follows` comment that names it.
-- kukw: tests VIEW_001.words; checks RequirementView.wordComments_ranges
#guard
  let shown (word : Lean.Name) := (wordComments comments word).map fun ((_, range), ds) => (range.first, range.last, ds)
  shown `Spec.two == #[(1, 2, #[`Spec.one, `Spec.two]), (6, 7, #[`Spec.gone, `Spec.two])] && shown `Spec.B == #[(12, 13, #[`Spec.B])] &&
    shown `Spec.other == #[] && shown `Spec.three == #[]

-- kukw: tests VIEW_001.term_implementations; checks RequirementView.termComments_ranges
#guard (termComments typeLinks comments `b).map (fun ((_, range), ds) => (range.first, range.last, ds)) == #[(12, 13, #[`Spec.B])] &&
  (termComments typeLinks comments `a).isEmpty

-- The fourth comment has a wrong form: it is neither shown nor reported.
-- kukw: tests VIEW_001.malformed_comment; checks RequirementView.testComments_malformed, RequirementView.implementationComments_malformed, RequirementView.missing_malformed
#guard comments.size == 6 && (comments[3]!.read matches .error _) &&
  testComments comments `SHOW_001.second == testComments (comments.eraseIdx! 3) `SHOW_001.second &&
  implementationComments followable comments `SHOW_001.first == implementationComments followable (comments.eraseIdx! 3) `SHOW_001.first &&
  wordComments comments `Spec.two == wordComments (comments.eraseIdx! 3) `Spec.two

-- The criteria at `proved` that no spec links to, those at `modelChecked` to
-- which no property of a Veil model is linked inside its model, and those at
-- `tested` that no well-formed `tests` comment names, are missing a link, as
-- `kukw check-links` finds them.
-- kukw: tests VIEW_001.missing_links; checks RequirementView.mem_missing, RequirementView.mem_missing_of_tested
run_cmd do
  let env ← Lean.getEnv
  let criteria := (Kukw.criteria env).filter (·.requirementId.toString.startsWith "SHOW_")
  let links := traceLinks env
  let names (set : Lean.NameSet) := (set.toList.map toString).toArray.qsort (· < ·)
  unless names (missing criteria links comments) == #["SHOW_001.third", "SHOW_004.set"] do
    Lean.throwError m!"unexpected missing links: {names (missing criteria links comments)}"
  unless names (missing criteria links #[]) == #["SHOW_001.second", "SHOW_001.third", "SHOW_004.set"] do
    Lean.throwError m!"unexpected missing links: {names (missing criteria links #[])}"

-- A comment of a wrong form changes none of the missing links.
-- kukw: tests VIEW_001.malformed_comment; checks RequirementView.missing_malformed
run_cmd do
  let env ← Lean.getEnv
  let criteria := (Kukw.criteria env).filter (·.requirementId.toString.startsWith "SHOW_")
  let links := traceLinks env
  let names (set : Lean.NameSet) := (set.toList.map toString).toArray.qsort (· < ·)
  unless names (missing criteria links (comments.eraseIdx! 3)) == names (missing criteria links comments) do
    Lean.throwError m!"a comment of a wrong form changes the missing links"

/-! ## How terms are shown -/

/-- A fictional glossary, in which `c` refers to `b`, and `b` to `a`. -/
meta def glossary : Array GlossaryTerm := #[
  { name := `a, definition := "the first" },
  { name := `b, display := some "term b", definition := { parts := [.text "after ", .term `a] } },
  { name := `other, definition := { parts := [.term `a] } },
  { name := `c, display := some "term c", definition := { parts := [.text "after ", .term `b, .text " and ", .term `b] } }]

/-- Words with and without a term, and with and without code, as they are shown. -/
meta def shownWords : Array WordEntry := #[
  { name := `Spec.B, term := some "term b", implementations := wordComments comments `Spec.B },
  { name := `Spec.other },
  { name := `Spec.two, implementations := wordComments comments `Spec.two },
  { name := `Spec.A, term := some "a" }]

/-- A requirement whose criterion refers to `c` and `a`, as it is shown. -/
meta def withTerms : Entry :=
  let criterion : Criterion := {
    requirementId := `SHOW_009, name := `one, statement := "One.", level := .proved,
    pattern := { trigger := some (.unwanted { parts := [.term `c, .text " fails"] }),
                 response := { parts := [.text "use ", .term `a, .text " in `{}`"] } } }
  .declared { id := `SHOW_009, title := "Terms", statement := "It has terms." } #[{ criterion, unused := #[`c], unimplemented := true, words := shownWords }]
    ((MissingLinks.reachedTerms glossary (MissingLinks.referencesOf #[criterion])).map fun term =>
      { term, implementations := termComments typeLinks comments term.name, unrepresented := term.name == `c
        unfollowed := if term.name == `b then #[`Spec.B] else #[]
        specs := if term.name == `b then
          #[{ name := `Spec.B, doc := some "What is b.", «module» := some `Specs.B
              text := some "structure B where\n  value : Nat", isDeclaration := true }] else #[] })

-- A term is shown with the type that is linked to it and the implementation that follows
-- this type, if there are any, and with the links that are missing. The criterion lacks
-- two, which count as two. A word without a term or without code is shown as such, and
-- is not counted.
-- kukw: tests VIEW_001.words, VIEW_001.words_shown, VIEW_001.pattern_sentence, VIEW_001.term_shown, VIEW_001.links_shown, VIEW_001.terms_shown, VIEW_001.term_links, VIEW_001.term_implementations, VIEW_001.missing_links, VIEW_001.summary, VIEW_001.formal_definitions
#guard render false true #[withTerms] == "\
SHOW_009: Terms
  Criteria: 1 proved
  Missing links: 4

  It has terms.

  Terms:
    a
      the first
    b, shown as term b
      after a
      Represented by:
        Spec.B, in Specs.B
          What is b.
          structure B where
            value : Nat
      Implemented at:
        Test.lean:12-13; follows Spec.B
      Missing: no implementation follows Spec.B with `follows`
    c, shown as term c
      after term b and term b
      Missing: no spec links a declaration to it with `formalizes`

  SHOW_009.one: proved
    One.
    IF term c fails, THEN THE SYSTEM SHALL use a in `{}`
    Words of the propositions:
      Spec.B: represents term b
        followed at Test.lean:12-13
      Spec.other: represents no term, and no code follows it
      Spec.two: represents no term
        followed at Test.lean:1-2
        followed at Test.lean:6-7
      Spec.A: represents a, and no code follows it
    Missing: no proposition that formalizes it uses the declaration of term c
    Missing: no implementation follows a predicate, a function or an action of its propositions with `follows`
"

-- With colors, a term is in magenta, which nothing else in the sentence is.
-- kukw: tests VIEW_001.term_color
#guard ((render true true #[withTerms]).splitOn "\n").contains
  "    \x1b[36mIF\x1b[0m \x1b[35mterm c\x1b[0m fails, \x1b[36mTHEN THE SYSTEM SHALL\x1b[0m use \x1b[35ma\x1b[0m in `{}`"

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
  let shown ← Lean.Elab.Command.liftCoreM <| entries (← Lean.getEnv) #[`SHOW_001, `SHOW_003, `SHOW_002, `SHOW_004] comments
  return render color commentsRead shown

/-- The text that is expected for the fictional requirements, without colors. -/
meta def expected : String := "\
SHOW_001: Three things
  Criteria: 2 proved, 1 tested
  Missing links: 2

  The system shall do three things.

  SHOW_001.first: proved
    The first thing holds.
    WHERE the first feature is included, WHILE the system is on, WHEN the first thing is asked for, THE SYSTEM SHALL do the first thing
    Formalized by:
      show_first
        A theorem proved by hand.
        ∀ n : Nat, n + 0 = n
      importedLtSucc, in KukwTest.TraceLink.Imported
        ∀ n : Nat, n < n + 1
    Missing: no implementation follows a predicate, a function or an action of its propositions with `follows`

  SHOW_001.second: tested
    The second thing is done.
    IF the second thing goes wrong, THEN THE SYSTEM SHALL report it
    Tested at:
      Test.lean:3-5; checks Spec.three, Spec.missing

  SHOW_001.third: proved
    The third thing holds.
    THE SYSTEM SHALL do the third thing
    Missing: no spec links to it with `formalizes`

SHOW_003: withdrawn
  Replaced by SHOW_002.

SHOW_002: Not tested
  Criteria: 1 untested
  Missing links: 0

  The system shall do something that is not tested.

  SHOW_002.done: untested
    Something is done.
    WHILE システムが動いている, THE SYSTEM SHALL 何かをする
    Tested at:
      Test.lean:3-5; checks Spec.three, Spec.missing

SHOW_004: A flag
  Criteria: 2 modelChecked
  Missing links: 2

  The system shall keep a flag.

  SHOW_004.boolean: modelChecked
    The flag is a Boolean.
    THE SYSTEM SHALL keep the flag a Boolean
    Formalized by:
      ShowTest.flag_bool
        flag = true ∨ flag = false
      ShowTest.set_flag
        action set_flag {
          flag := true
        }
    Missing: no implementation follows a predicate, a function or an action of its propositions with `follows`

  SHOW_004.set: modelChecked
    The flag is set.
    THE SYSTEM SHALL set the flag
    Formalized by:
      ShowTest.set_flag
        action set_flag {
          flag := true
        }
    Missing: no property of a Veil model is linked to it inside its model
"

-- Each requirement is shown with its summary, and each criterion with its
-- pattern, its level and its links; each linked declaration with its doc
-- comment, its module and what the spec writes, also the declaration of an
-- action of a Veil model; a withdrawn requirement with
-- its reason. Long lines are not wrapped. While a module is elaborated, the doc
-- comments of imported declarations are not loaded, so the theorem of another
-- module is shown without its doc comment here; `scripts/test-show-requirements.py`
-- checks it with the command.
-- kukw: tests VIEW_001.summary, VIEW_001.criterion_shown, VIEW_001.links_shown, VIEW_001.formal_definitions, VIEW_001.withdrawn, VIEW_001.not_wrapped, VIEW_001.missing_links, VIEW_001.spec_links, VIEW_001.test_links
run_cmd do
  let text ← shownText false true
  unless text == expected do
    Lean.throwError m!"unexpected text:\n{text}"

-- Without comments read, the text says so first.
-- kukw: tests PROJ_002.not_set_reported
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
    "  \x1b[1mCriteria:\x1b[0m 2 proved, 1 tested\n",
    "  \x1b[1;31mMissing links:\x1b[0m \x1b[31m2\x1b[0m\n",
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
