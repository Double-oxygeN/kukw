module

public import Kukw.LinkRange
meta import Kukw.LinkRange

/-!
Tests for `Kukw.LinkRange`.

The functions are tested against the spec `LinkRanges` in the formal base: each
test checks the claims of the theorems that its `kukw:` comment names after
`checks`, with representative values. The requirements, the criteria and the
terms are fictional.

The texts of the files below are written as lists of lines in strings, so that
no line of this file that is not a trace link of its own starts with `--` and
`kukw:`.
-/

open Kukw Kukw.LinkRange

/-- The lines of a file whose line comments start with `lineComment`. -/
meta def linesIn (lineComment : String) (lines : List String) : Array Line :=
  linesOf lineComment ("\n".intercalate lines)

/-- The first and the last line of the range of each comment of `lines`, except `kukw: end`. -/
meta def ranges (lines : List String) (lineComment : String := "--") : List (Nat × Nat) :=
  let ls := linesIn lineComment lines
  ls.toList.zipIdx.filterMap fun
    | (.comment _ (.ok { kind := .rangeEnd, .. }), _) => none
    | (.comment .., i) => let r := range ls i; some (r.first, r.last)
    | _ => none

/-- What the check reports for `lines`, as lines of a file `a`. -/
meta def reported (lines : List String) (lineComment : String := "--") : Array Problem :=
  problems "a" (linesIn lineComment lines)

/-! ## The indentation of a comment -/

/-- The indentation of the comment `text`, if it is one. -/
meta def indentation? (text : String) (lineComment : String := "--") : Option Nat :=
  match lineOf lineComment text with
  | .comment n _ => some n
  | _ => none

-- A tab counts as one character, as a space does.
-- kukw: tests TRACE_008.indentation; checks LinkRanges.lineOf_comment, LinkRanges.indentation_of_lineOf
#guard indentation? "-- kukw: tests REQ_001.a" == some 0 && indentation? "  --kukw: end\r" == some 2 &&
  indentation? "\t-- kukw: tests REQ_001.a" == some 1 && indentation? " \t # kukw: implement" "#" == some 3 &&
  indentation? "  def f := 1 -- kukw: end" == none && indentation? "  -- A comment." == none && indentation? "  " == none

/-! ## The range of a comment -/

-- A range ends before the next comment with the same indentation, and at the
-- last line that is not blank, also at the end of the file.
-- kukw: tests TRACE_008.range; checks LinkRanges.range_spec
#guard ranges [
    "-- kukw: implements REQ_001.a",
    "/-- A doc comment. -/",
    "def f := 1",
    "",
    "def g := 2",
    "  \t",
    "",
    "-- kukw: tests REQ_001.a",
    "#guard f == 1",
    "",
    ""] == [(1, 5), (8, 9)]

-- A linked field of a linked structure: its range is inside that of the
-- structure, and `kukw: end` at its indentation ends only its own.
-- kukw: tests TRACE_008.range; checks LinkRanges.range_spec
#guard ranges [
    "-- kukw: implements user",
    "structure User where",
    "  name : String",
    "  -- kukw: implements last_login",
    "  lastLogin : UInt64",
    "  -- kukw: end",
    "  email : String",
    "  deriving Repr",
    "",
    "-- kukw: implements REQ_001.a",
    "def f := 1"] == [(1, 8), (4, 5), (10, 11)]

-- Without `kukw: end`, the range of the field goes on after the structure, since
-- a line of code with a lesser indentation does not end a range.
-- kukw: tests TRACE_008.range; checks LinkRanges.range_spec
#guard ranges [
    "structure User where",
    "  -- kukw: implements last_login",
    "  lastLogin : UInt64",
    "def f := 1",
    "-- kukw: implements REQ_001.a",
    "def g := 1"] == [(2, 4), (5, 6)]

-- One `kukw: end` with a lesser indentation ends every range inside, such as
-- those of a class and of its last method.
-- kukw: tests TRACE_008.range, TRACE_008.useless_end; checks LinkRanges.range_spec, LinkRanges.uselessEnd_mem_problems
#guard
  let lines := [
    "# kukw: tests REQ_001.a",
    "class Test:",
    "    # kukw: tests REQ_001.b",
    "    def test(self):",
    "        s = '''",
    "text with a lesser indentation",
    "'''",
    "",
    "# kukw: end",
    "def helper(): pass"]
  ranges lines "#" == [(1, 7), (3, 7)] && reported lines "#" == #[]

-- A comment of a wrong form ends a range, and has one.
-- kukw: tests TRACE_008.range; checks LinkRanges.range_spec
#guard ranges ["-- kukw: implements REQ_001.a", "def f := 1", "-- kukw: implement REQ_001.a", "def g := 1"] ==
  [(1, 2), (3, 4)]

/-! ## What the check reports -/

-- A `kukw: end` is reported with nothing before it, after another one, below a
-- link with a lesser indentation, and when a comment between the two has ended
-- the range.
-- kukw: tests TRACE_008.useless_end; checks LinkRanges.uselessEnd_mem_problems
#guard reported ["def f := 1", "-- kukw: end"] == #[.uselessEnd "a" 2] &&
  reported ["-- kukw: tests REQ_001.a", "#guard true", "-- kukw: end", "", "-- kukw: end"] == #[.uselessEnd "a" 5] &&
  reported ["-- kukw: tests REQ_001.a", "#guard true", "  -- kukw: end"] == #[.uselessEnd "a" 3] &&
  reported ["  -- kukw: tests REQ_001.a", "  code", "-- kukw: tests REQ_001.b", "code", "  -- kukw: end"] == #[.uselessEnd "a" 5]

-- It is not reported when it ends the range of a comment of a wrong form.
-- kukw: tests TRACE_008.useless_end; checks LinkRanges.uselessEnd_mem_problems
#guard reported ["-- kukw: implement REQ_001.a", "def f := 1", "-- kukw: end"] == #[]

-- A link is reported when it stands above another one, also with a blank line
-- between them, above a `kukw: end`, and at the end of a file.
-- kukw: tests TRACE_008.no_code; checks LinkRanges.noCode_mem_problems
#guard reported ["-- kukw: tests REQ_001.a", "-- kukw: tests REQ_001.b", "", "-- kukw: tests REQ_001.c", "#guard true"] ==
    #[.noCode "a" 1, .noCode "a" 2] &&
  reported ["-- kukw: tests REQ_001.a", "-- kukw: end"] == #[.noCode "a" 1] &&
  reported ["-- kukw: tests REQ_001.a", "", ""] == #[.noCode "a" 1]

-- A link with only another link in its range has no code of its own, but the
-- code of an inner range is in the outer one too.
-- kukw: tests TRACE_008.no_code; checks LinkRanges.noCode_mem_problems
#guard reported ["-- kukw: tests REQ_001.a", "  -- kukw: tests REQ_001.b"] == #[.noCode "a" 1, .noCode "a" 2] &&
  reported ["-- kukw: tests REQ_001.a", "  -- kukw: tests REQ_001.b", "  code"] == #[]

-- A comment of a wrong form is not reported for its range, and neither is a doc
-- comment between two links, which is a line of code here.
-- kukw: tests TRACE_008.no_code; checks LinkRanges.noCode_mem_problems
#guard reported ["-- kukw: implement REQ_001.a", "-- kukw: end now"] == #[] &&
  reported ["-- kukw: implements REQ_001.a", "/-- A doc comment. -/", "-- kukw: implements REQ_001.b", "def f := 1"] == #[]

-- kukw: tests TRACE_008.report
#guard (Problem.uselessEnd "src/a.lean" 3).message ==
    "error: src/a.lean:3: `kukw: end` ends no range: every link before it has a lesser indentation, or its range has already ended" &&
  (Problem.noCode "src/a.lean" 4).message ==
    "error: src/a.lean:4: the link covers no code: there is none before the next `kukw:` comment with the same or a lesser indentation, or before the end of the file, so write one comment directly above each declaration or command"
