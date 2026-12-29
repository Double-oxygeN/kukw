module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Reading trace link comments

The implementation of a project links to the types and the definitions of the specs
that it corresponds to, and the tests to acceptance criteria and to the claims that
they check, with `kukw:` line comments, such as
`kukw: follows RequirementIdText.nextNumber` or
`kukw: tests REQ_001.shows_next; checks RequirementIdText.lt_nextNumber`
after `--` in Lean. `kukw: end` links nothing: it ends the ranges of code of the
links before it, as `Kukw.LinkRange` finds them.

`Kukw.TraceComment.parse?` reads the text of one such comment, without the
characters that start the comment in its language, such as `--` or `#`. It
checks the form only: whether the criteria and the spec declarations exist in the formal base is checked where the comments of a
project are read.
-/

public section

namespace Kukw

open Lean

-- kukw: follows TraceComments.Link
/-- The kind of a trace link comment. -/
inductive TraceComment.Kind where
  /-- The implementation links the spec declarations that it corresponds to. -/
  | follows
  /-- A test links the criteria it checks, and the spec declarations whose claims it checks. -/
  | tests
  /-- `end` links nothing, and ends the ranges of the links before it. -/
  | rangeEnd
  deriving Repr, DecidableEq, Inhabited

/-- The word that names the kind in a comment. -/
def TraceComment.Kind.word : TraceComment.Kind → String
  | .follows => "follows"
  | .tests => "tests"
  | .rangeEnd => "end"

/-- The word before the spec declarations of the kind: none for `end`, which names no declarations. -/
def TraceComment.Kind.declarationWord : TraceComment.Kind → String
  | .follows => "follows"
  | .tests => "checks"
  | .rangeEnd => ""

/--
A trace link comment of the implementation or the tests, such as
`kukw: tests REQ_001.shows_next; checks RequirementIdText.lt_nextNumber`.
-/
structure TraceComment where
  /-- The kind of the link. -/
  kind : TraceComment.Kind
  /--
  The acceptance criteria after `tests`, such as `REQ_001.shows_next`, in the order
  written. Empty for `follows` and `end`.
  -/
  references : Array Name := #[]
  /--
  The full names of the spec declarations that the implementation follows or
  that the test checks, in the order written. Empty when the comment names none.
  -/
  declarations : Array Name := #[]
  deriving Repr, DecidableEq, Inhabited

namespace TraceComment

-- kukw: follows TraceCommentText.marker
/-- The marker that starts a trace link comment, matched without regard to case. -/
def marker : String := "kukw:"

-- kukw: follows TraceCommentText.splitWord
/-- Splits `s`, without leading whitespace, at its first whitespace into the word before it and the trimmed rest. -/
private def splitWord (s : String) : String × String :=
  let cs := s.trimAscii.toString.toList
  let word := cs.takeWhile (!·.isWhitespace)
  (String.ofList word, (String.ofList (cs.drop word.length)).trimAscii.toString)

-- kukw: follows TraceCommentText.readName
/-- The name written as `s`, if `s` is a name of identifiers separated by dots, such as `RequirementIdText.lt_nextNumber`. -/
private def readName? (s : String) : Option Name :=
  let parts := s.splitOn "."
  if parts.all isPlainIdent then
    some (parts.foldl Name.mkStr .anonymous)
  else
    none

-- kukw: follows TraceCommentText.readCriterion
/-- Reads an acceptance criterion after `tests`. -/
private def readCriterion (s : String) : Except String Name :=
  match s.splitOn "." with
  | [id, name] =>
    if (splitRequirementId? id).isSome && isPlainIdent name then .ok (Name.mkStr (.mkSimple id) name)
    else notCriterion
  | _ => notCriterion
where
  notCriterion : Except String Name :=
    .error s!"`{s}` is not an acceptance criterion: `tests` names criteria, such as `REQ_001.name`"

-- kukw: follows TraceCommentText.readList
/-- The items of a list separated by commas, trimmed. -/
private def items (s : String) : List String :=
  (s.splitOn ",").map (·.trimAscii.toString)

/-- Reads a non-empty list, separated by commas, with `read`; `what` names an item in the errors. -/
private def readList (what : String) (s : String) (read : String → Except String Name) :
    Except String (Array Name) := do
  if s.isEmpty then
    throw s!"no {what}"
  let mut names := #[]
  for item in items s do
    if item.isEmpty then
      throw s!"an empty {what} in `{s}`"
    names := names.push (← read item)
  return names

/-- Reads the full names of spec declarations after the word `word`. -/
private def readNames (word s : String) : Except String (Array Name) :=
  readList s!"declaration after `{word}`" s fun s =>
    match readName? s with
    | some name => .ok name
    | none => .error s!"`{s}` is not the full name of a declaration, such as `RequirementIdText.lt_nextNumber`"

-- kukw: follows TraceCommentText.readDeclarations
/-- Reads the declarations that a test checks from the text after the semicolon `tail?`, if there is one. -/
private def readChecks (tail? : Option String) : Except String (Array Name) := do
  let some tail := tail? | return #[]
  let (word, names) := splitWord tail
  let expected := Kind.tests.declarationWord
  if word.isEmpty then
    throw s!"nothing after the semicolon: expected `{expected}`"
  if word != expected then
    throw s!"expected `{expected}` after the semicolon, but found `{word}`"
  readNames word names

-- kukw: follows TraceCommentText.readBody
/-- Reads the text of a trace link comment after the marker. -/
private def parseBody (body : String) : Except String TraceComment := do
  let (head, tail?) ← match body.splitOn ";" with
    | [head] => pure (head, none)
    | [head, tail] => pure (head, some tail)
    | _ => throw "more than one semicolon"
  let (kindWord, rest) := splitWord head
  match kindWord with
  | "follows" =>
    if tail?.isSome then
      throw "a semicolon after `follows`: it names the declarations of the specs that the code corresponds to, and nothing else"
    return { kind := .follows, declarations := ← readNames kindWord rest }
  | "tests" =>
    return { kind := .tests, references := ← readList "reference after `tests`" rest readCriterion, declarations := ← readChecks tail? }
  | "end" =>
    unless rest.isEmpty && tail?.isNone do
      throw "`end` stands alone: nothing comes after it"
    return { kind := .rangeEnd }
  | "" => throw "no kind: expected `follows`, `tests` or `end`"
  | w => throw s!"unknown kind `{w}`: expected `follows`, `tests` or `end`"

-- kukw: follows TraceCommentText.read
/--
Reads `text`, the text of a line comment without the characters that start the
comment, as a trace link comment.
Returns `none` when `text` does not start with the marker `kukw:`, matched
without regard to case after leading whitespace, so that it is not a trace link;
otherwise, the trace link, or an error that says what is wrong with its form.
-/
def parse? (text : String) : Option (Except String TraceComment) :=
  let cs := text.trimAscii.toString.toList
  if (String.ofList (cs.take marker.length)).toLower != marker then
    none
  else
    some <| (parseBody (String.ofList (cs.drop marker.length))).mapError
      (s!"malformed trace link comment: " ++ ·)

end TraceComment

end Kukw

end
