module

public import Kukw.TraceComment

/-!
# The range of code that a trace link comment covers

A `kukw:` comment of the implementation or the tests covers the lines from the
comment on, before the next `kukw:` comment with the same or a lesser
indentation. `kukw: end` ends the ranges before it in the same way, and covers
nothing. `Kukw.LinkRange.range` finds the range of a comment from the lines of
its file alone, without parsing the language of the file, and
`Kukw.LinkRange.problems` finds each `kukw: end` that ends no range, and each
link whose range has no code.
-/

public section

namespace Kukw

-- kukw: implements link_range; follows LinkRanges.Range
/-- The lines of a file that a trace link comment covers, from 1. -/
structure LinkRange where
  /-- The first line, that of the comment. -/
  first : Nat
  /-- The last line. -/
  last : Nat
  deriving BEq, Repr, Inhabited

namespace LinkRange

/-- A line of a file of the implementation or the tests. -/
inductive Line where
  /-- A line of whitespace alone. -/
  | blank
  /-- A line that is neither blank nor a trace link comment, such as one with another comment. -/
  | code
  /-- A trace link comment, with its indentation, and the trace link, or the error of its form. -/
  | comment (indentation : Nat) (read : Except String TraceComment)
  deriving Repr, Inhabited

-- kukw: implements TRACE_008.indentation; follows LinkRanges.lineOf_comment, LinkRanges.indentation_of_lineOf
/--
The line with the text `text`, in a file whose line comments start with
`lineComment`. The indentation of a comment is the number of the whitespace
characters before it, where a tab counts as one.
-/
def lineOf (lineComment text : String) : Line :=
  let rest := text.trimAsciiStart.toString
  if rest.isEmpty then .blank
  else if !rest.startsWith lineComment then .code
  else match TraceComment.parse? (rest.drop lineComment.length).toString with
    | none => .code
    | some read => .comment (text.length - rest.length) read

/-- The lines of the text `text` of a file whose line comments start with `lineComment`. -/
def linesOf (lineComment text : String) : Array Line :=
  (text.splitOn "\n").toArray.map (lineOf lineComment)

-- kukw: implements TRACE_008.range; follows LinkRanges.range_spec
/--
The range of the comment at the index `i`, from 0, of the lines `lines`: it ends
at the last line that is not blank before the next comment, of any form, with
the same or a lesser indentation, or of the rest of the file. A line that is not
a comment is a range of its own.
-/
def range (lines : Array Line) (i : Nat) : LinkRange := Id.run do
  let mut last := i
  if let some (.comment indentation _) := lines[i]? then
    for j in [i + 1 : lines.size] do
      match lines[j]? with
      | some (.comment other _) =>
        if other ≤ indentation then break
        last := j
      | some .code => last := j
      | _ => continue
  return { first := i + 1, last := last + 1 }

/-! ## The check -/

/-- What the check of the ranges of a file reports, with the line of the comment, from 1. -/
inductive Problem where
  /-- A `kukw: end` that ends no range. -/
  | uselessEnd (file : String) (line : Nat)
  /-- A link whose range has no code. -/
  | noCode (file : String) (line : Nat)
  deriving BEq, Repr, Inhabited

-- kukw: implements TRACE_008.useless_end, TRACE_008.no_code; follows LinkRanges.uselessEnd_mem_problems, LinkRanges.noCode_mem_problems
/--
What the check reports for the lines `lines` of the file `file`, in their order.
A comment of a wrong form starts and ends ranges as a link does, but nothing is
reported for its range, because its form is reported.
-/
def problems (file : String) (lines : Array Line) : Array Problem := Id.run do
  let mut found := #[]
  -- The indentations of the comments whose ranges are open.
  let mut opened : List Nat := []
  for (line, i) in lines.zipIdx do
    let .comment indentation read := line | continue
    let rest := opened.filter (· < indentation)
    if let .ok { kind := .rangeEnd, .. } := read then
      if rest.length == opened.length then
        found := found.push (.uselessEnd file (i + 1))
      opened := rest
    else
      opened := indentation :: rest
      let { first, last } := range lines i
      if (read matches .ok _) && !(lines.extract (first - 1) last).any (· matches .code) then
        found := found.push (.noCode file (i + 1))
  return found

-- kukw: implements TRACE_008.report
/-- The line of the report for `problem`. -/
def Problem.message : Problem → String
  | .uselessEnd file line =>
    s!"error: {file}:{line}: `kukw: end` ends no range: every link before it has a lesser indentation, or its range has already ended"
  | .noCode file line =>
    s!"error: {file}:{line}: the link covers no code: there is none before the next `kukw:` comment with the same or a lesser indentation, or before the end of the file, so write one comment directly above each declaration or command"

end LinkRange

end Kukw

end
