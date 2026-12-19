module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Reading trace link comments

The implementation and the tests of a project link to requirements, acceptance
criteria and spec declarations with `kukw:` line comments, such as
`kukw: implements REQ_001; follows RequirementIdText.nextNumber` or
`kukw: tests REQ_001.shows_next; checks RequirementIdText.lt_nextNumber`
after `--` in Lean.

`Kukw.TraceComment.parse?` reads the text of one such comment, without the
characters that start the comment in its language, such as `--` or `#`. It
checks the form only: whether the requirements, the criteria and the spec
declarations exist in the formal base is checked where the comments of a
project are read.
-/

public section

namespace Kukw

open Lean

-- kukw: implements TRACE_004
/-- The kind of a trace link comment. -/
inductive TraceComment.Kind where
  /-- The implementation links the requirements it implements, and the spec declarations it follows. -/
  | implements
  /-- A test links the criteria it checks, and the spec declarations whose claims it checks. -/
  | tests
  deriving Repr, DecidableEq, Inhabited

/-- The word that names the kind in a comment. -/
def TraceComment.Kind.word : TraceComment.Kind → String
  | .implements => "implements"
  | .tests => "tests"

/-- The word that names the spec declarations of the kind, after the semicolon. -/
def TraceComment.Kind.declarationWord : TraceComment.Kind → String
  | .implements => "follows"
  | .tests => "checks"

-- kukw: implements TRACE_004
/--
A trace link comment of the implementation or the tests, such as
`kukw: tests REQ_001.shows_next; checks RequirementIdText.lt_nextNumber`.
-/
structure TraceComment where
  /-- The kind of the link. -/
  kind : TraceComment.Kind
  /--
  The requirements, after `implements`, or the acceptance criteria, after
  `tests`, in the order written, such as `REQ_001` or `REQ_001.shows_next`.
  -/
  references : Array Name
  /--
  The full names of the spec declarations that the implementation follows or
  that the test checks, in the order written. Empty when the comment names none.
  -/
  declarations : Array Name := #[]
  deriving Repr, DecidableEq, Inhabited

namespace TraceComment

/-- The marker that starts a trace link comment, matched without regard to case. -/
def marker : String := "kukw:"

/-- Splits `s`, without leading whitespace, at its first whitespace into the word before it and the trimmed rest. -/
private def splitWord (s : String) : String × String :=
  let cs := s.trimAscii.toString.toList
  let word := cs.takeWhile (!·.isWhitespace)
  (String.ofList word, (String.ofList (cs.drop word.length)).trimAscii.toString)

/-- Whether `s` is an atomic identifier without escapes, such as `shows_next`. -/
private def isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => isIdFirst c && cs.all isIdRest
  | [] => false

/-- The name written as `s`, if `s` is a name of identifiers separated by dots, such as `RequirementIdText.lt_nextNumber`. -/
private def readName? (s : String) : Option Name :=
  let parts := s.splitOn "."
  if parts.all isIdent then
    some (parts.foldl Name.mkStr .anonymous)
  else
    none

/-- The items of a list separated by commas, trimmed. -/
private def items (s : String) : List String :=
  (s.splitOn ",").map (·.trimAscii.toString)

/-- Reads a reference after the kind `kind`: a requirement ID after `implements`, a criterion after `tests`. -/
private def readReference (kind : Kind) (s : String) : Except String Name :=
  match kind, s.splitOn "." with
  | .implements, [id] =>
    if (splitRequirementId? id).isSome then .ok (.mkSimple id) else notReference
  | .tests, [id, name] =>
    if (splitRequirementId? id).isSome && isIdent name then .ok (Name.mkStr (.mkSimple id) name)
    else notReference
  | _, _ => notReference
where
  notReference : Except String Name :=
    match kind with
    | .implements => .error s!"`{s}` is not a requirement ID: `implements` names requirements, such as `REQ_001`"
    | .tests => .error s!"`{s}` is not an acceptance criterion: `tests` names criteria, such as `REQ_001.name`"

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

/-- Reads the text of a trace link comment after the marker. -/
private def parseBody (body : String) : Except String TraceComment := do
  let (head, tail?) ← match body.splitOn ";" with
    | [head] => pure (head, none)
    | [head, tail] => pure (head, some tail)
    | _ => throw "more than one semicolon"
  let (kindWord, refs) := splitWord head
  let kind ← match kindWord with
    | "implements" => pure Kind.implements
    | "tests" => pure Kind.tests
    | "" => throw "no kind: expected `implements` or `tests`"
    | w => throw s!"unknown kind `{w}`: expected `implements` or `tests`"
  let references ← readList s!"reference after `{kind.word}`" refs (readReference kind)
  let some tail := tail? | return { kind, references }
  let (declWord, decls) := splitWord tail
  let other := match kind with | .implements => Kind.tests | .tests => Kind.implements
  if declWord == other.declarationWord then
    throw s!"`{declWord}` is written after `{other.word}`, not after `{kind.word}`: use `{kind.declarationWord}`"
  if declWord.isEmpty then
    throw s!"nothing after the semicolon: expected `{kind.declarationWord}`"
  if declWord != kind.declarationWord then
    throw s!"expected `{kind.declarationWord}` after the semicolon, but found `{declWord}`"
  let declarations ← readList s!"declaration after `{declWord}`" decls fun s =>
    match readName? s with
    | some name => .ok name
    | none => .error s!"`{s}` is not the full name of a declaration, such as `RequirementIdText.lt_nextNumber`"
  return { kind, references, declarations }

-- kukw: implements TRACE_004; follows TraceCommentText.read, TraceCommentText.readBody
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
