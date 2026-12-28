module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Reading trace link comments

The implementation and the tests of a project link to acceptance criteria, terms
of the glossary and spec declarations with `kukw:` line comments, such as
`kukw: implements REQ_001.shows_next; follows RequirementIdText.nextNumber`,
`kukw: implements used_id; follows RequirementIds.UsedId` or
`kukw: tests REQ_001.shows_next; checks RequirementIdText.lt_nextNumber`
after `--` in Lean. `kukw: end` links nothing: it ends the ranges of code of the
links before it, as `Kukw.LinkRange` finds them.

`Kukw.TraceComment.parse?` reads the text of one such comment, without the
characters that start the comment in its language, such as `--` or `#`. It
checks the form only: whether the criteria, the terms and the spec
declarations exist in the formal base is checked where the comments of a
project are read.
-/

public section

namespace Kukw

open Lean

-- kukw: implements trace_link_comment; follows TraceComments.Link
/-- The kind of a trace link comment. -/
inductive TraceComment.Kind where
  /-- The implementation links the acceptance criteria that it implements, or the terms that it treats, and the spec declarations it follows. -/
  | implements
  /-- A test links the criteria it checks, and the spec declarations whose claims it checks. -/
  | tests
  /-- `end` links nothing, and ends the ranges of the links before it. -/
  | rangeEnd
  deriving Repr, DecidableEq, Inhabited

/-- The word that names the kind in a comment. -/
def TraceComment.Kind.word : TraceComment.Kind → String
  | .implements => "implements"
  | .tests => "tests"
  | .rangeEnd => "end"

/-- The word that names the spec declarations of the kind, after the semicolon: none for `end`, which names no declarations. -/
def TraceComment.Kind.declarationWord : TraceComment.Kind → String
  | .implements => "follows"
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
  The acceptance criteria, such as `REQ_001.shows_next`, or, after `implements`,
  the reference names of terms, such as `used_id`, in the order written. A
  comment names criteria or terms, not both: `isTerm` tells them apart. Empty
  only for `end`.
  -/
  references : Array Name
  /--
  The full names of the spec declarations that the implementation follows or
  that the test checks, in the order written. Empty when the comment names none.
  -/
  declarations : Array Name := #[]
  deriving Repr, DecidableEq, Inhabited

namespace TraceComment

/-- Whether the reference `ref` of a comment is a term, and not an acceptance criterion: it has one component. -/
def isTerm (ref : Name) : Bool := ref.isAtomic

-- kukw: implements TRACE_004.marker, TRACE_004.not_a_link; follows TraceCommentText.marker
/-- The marker that starts a trace link comment, matched without regard to case. -/
def marker : String := "kukw:"

-- kukw: implements TRACE_004.references, TRACE_004.spec_declarations; follows TraceCommentText.splitWord
/-- Splits `s`, without leading whitespace, at its first whitespace into the word before it and the trimmed rest. -/
private def splitWord (s : String) : String × String :=
  let cs := s.trimAscii.toString.toList
  let word := cs.takeWhile (!·.isWhitespace)
  (String.ofList word, (String.ofList (cs.drop word.length)).trimAscii.toString)

-- kukw: implements TRACE_004.spec_declarations; follows TraceCommentText.readName
/-- The name written as `s`, if `s` is a name of identifiers separated by dots, such as `RequirementIdText.lt_nextNumber`. -/
private def readName? (s : String) : Option Name :=
  let parts := s.splitOn "."
  if parts.all isPlainIdent then
    some (parts.foldl Name.mkStr .anonymous)
  else
    none

-- kukw: implements TRACE_004.references, TRACE_004.malformed; follows TraceCommentText.readTerm, TraceCommentText.readCriterion
/-- Reads a reference after the kind `kind`: an acceptance criterion, or, after `implements`, the reference name of a term. -/
private def readReference (kind : Kind) (s : String) : Except String Name :=
  match kind, s.splitOn "." with
  | .implements, [name] =>
    if isValidTermName name then .ok (.mkSimple name)
    else if (splitRequirementId? name).isSome then
      .error s!"`{name}` is a requirement: `implements` names its acceptance criteria, such as `{name}.name`, or terms of the glossary"
    else notReference
  | _, [id, name] =>
    if (splitRequirementId? id).isSome && isPlainIdent name then .ok (Name.mkStr (.mkSimple id) name)
    else notReference
  | _, _ => notReference
where
  notReference : Except String Name :=
    match kind with
    | .implements => .error s!"`{s}` is neither an acceptance criterion nor a term: `implements` names criteria, such as `REQ_001.name`, or terms, such as `used_id`"
    | _ => .error s!"`{s}` is not an acceptance criterion: `tests` names criteria, such as `REQ_001.name`"

-- kukw: implements TRACE_004.references, TRACE_004.spec_declarations, TRACE_004.malformed; follows TraceCommentText.readList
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

-- kukw: implements TRACE_004.references, TRACE_004.spec_declarations, TRACE_004.range_end, TRACE_004.read, TRACE_004.malformed, TRACE_004.malformed_message; follows TraceCommentText.readBody, TraceCommentText.readDeclarations
/-- Reads the text of a trace link comment after the marker. -/
private def parseBody (body : String) : Except String TraceComment := do
  let (head, tail?) ← match body.splitOn ";" with
    | [head] => pure (head, none)
    | [head, tail] => pure (head, some tail)
    | _ => throw "more than one semicolon"
  let (kindWord, refs) := splitWord head
  if kindWord == Kind.rangeEnd.word then
    unless refs.isEmpty && tail?.isNone do
      throw "`end` stands alone: nothing comes after it"
    return { kind := .rangeEnd, references := #[] }
  let kind ← match kindWord with
    | "implements" => pure Kind.implements
    | "tests" => pure Kind.tests
    | "" => throw "no kind: expected `implements`, `tests` or `end`"
    | w => throw s!"unknown kind `{w}`: expected `implements`, `tests` or `end`"
  let references ← readList s!"reference after `{kind.word}`" refs (readReference kind)
  if let (some term, some criterion) := (references.find? isTerm, references.find? (!isTerm ·)) then
    throw s!"`{criterion}` is an acceptance criterion and `{term}` is a term: a comment names criteria or terms, not both"
  let some tail := tail? | return { kind, references }
  let (declWord, decls) := splitWord tail
  let other := if kind == .implements then Kind.tests else Kind.implements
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

-- kukw: implements TRACE_004.marker, TRACE_004.not_a_link, TRACE_004.read, TRACE_004.malformed; follows TraceCommentText.read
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
