module

public import Kukw.TraceComment
meta import Kukw.TraceComment

/-!
Tests for `Kukw.TraceComment`.
The requirements, the criteria and the declarations are fictional.
-/

open Kukw

/-- The trace link read from `text`, if it is one and has the right form. -/
meta def readOk? (text : String) : Option TraceComment :=
  match TraceComment.parse? text with
  | some (.ok link) => some link
  | _ => none

/-- The error for `text`, if it is a trace link of a wrong form. -/
meta def readError? (text : String) : Option String :=
  match TraceComment.parse? text with
  | some (.error e) => some e
  | _ => none

/-- Whether `text` is a trace link of a wrong form whose error contains `part`. -/
meta def failsWith (text part : String) : Bool :=
  match readError? text with
  | some e => (e.splitOn part).length > 1
  | none => false

/-! ## The marker -/

-- kukw: tests TRACE_004.marker; checks TraceCommentText.read_eq_none_iff
#guard (readOk? " kukw: implements REQ_001").isSome && (readOk? "Kukw: implements REQ_001").isSome &&
  (readOk? "KUKW: implements REQ_001").isSome && (readOk? "\tkukw:implements REQ_001").isSome

-- Other text is not a trace link, and not an error.
-- kukw: tests TRACE_004.not_a_link; checks TraceCommentText.read_eq_none_iff
#guard (TraceComment.parse? " The next number.").isNone && (TraceComment.parse? "").isNone &&
  (TraceComment.parse? " see kukw: implements REQ_001").isNone && (TraceComment.parse? " kukw implements REQ_001").isNone

/-! ## References -/

-- kukw: tests TRACE_004.references, TRACE_004.read; checks TraceCommentText.read_text
#guard readOk? " kukw: implements REQ_001" == some { kind := .implements, references := #[`REQ_001] }

-- Whitespace around the items does not matter.
-- kukw: tests TRACE_004.references, TRACE_004.read; checks TraceCommentText.read_text, TraceCommentText.strip_body_of_read
#guard readOk? " kukw: implements REQ_002, CORE_1000 ,REQ_001" ==
  some { kind := .implements, references := #[`REQ_002, `CORE_1000, `REQ_001] }

-- kukw: tests TRACE_004.references, TRACE_004.read; checks TraceCommentText.read_text
#guard readOk? " kukw: tests REQ_001.highest_plus_one, REQ_001.first_is_001" ==
  some { kind := .tests, references := #[`REQ_001.highest_plus_one, `REQ_001.first_is_001] }

/-! ## Spec declarations -/

-- kukw: tests TRACE_004.spec_declarations, TRACE_004.read; checks TraceCommentText.read_text
#guard readOk? " kukw: implements REQ_001, REQ_002; follows RequirementIdText.nextNumber, RequirementIds.withdraw" ==
  some { kind := .implements, references := #[`REQ_001, `REQ_002],
         declarations := #[`RequirementIdText.nextNumber, `RequirementIds.withdraw] }

-- kukw: tests TRACE_004.spec_declarations, TRACE_004.read; checks TraceCommentText.read_text, TraceCommentText.strip_body_of_read
#guard readOk? " kukw: tests REQ_001.highest_plus_one;checks RequirementIdText.lt_nextNumber " ==
  some { kind := .tests, references := #[`REQ_001.highest_plus_one],
         declarations := #[`RequirementIdText.lt_nextNumber] }

-- A name of one component, and a name with primes and digits.
-- kukw: tests TRACE_004.spec_declarations; checks TraceCommentText.read_text
#guard (readOk? " kukw: tests REQ_001.a; checks lt_nextNumber, Spec.v2.foo'").map (·.declarations) ==
  some #[`lt_nextNumber, `Spec.v2.foo']

-- Neither whitespace nor a comma, a semicolon or a dot is a character of an
-- identifier, as the spec of the text of a trace link assumes.
-- kukw: tests TRACE_004.spec_declarations, TRACE_004.malformed
#guard [' ', '\t', '\r', '\n', ',', ';', '.'].all fun c => !Lean.isIdFirst c && !Lean.isIdRest c

/-! ## Errors -/

-- A trace link of a wrong form is read into an error, which says what is wrong.

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: implement REQ_001" "unknown kind `implement`" &&
  failsWith " kukw: Tests REQ_001.a" "unknown kind `Tests`" && failsWith " kukw:" "no kind"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: implements" "no reference after `implements`" &&
  failsWith " kukw: tests ; checks Spec.foo" "no reference after `tests`" &&
  failsWith " kukw: implements REQ_001,, REQ_002" "an empty reference" &&
  failsWith " kukw: implements REQ_001," "an empty reference"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: implements REQ_001.highest_plus_one" "`REQ_001.highest_plus_one` is not a requirement ID" &&
  failsWith " kukw: implements REQ_1" "`REQ_1` is not a requirement ID" &&
  failsWith " kukw: implements REQ_001 REQ_002" "`REQ_001 REQ_002` is not a requirement ID"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: tests REQ_001" "`REQ_001` is not an acceptance criterion" &&
  failsWith " kukw: tests REQ_001.a.b" "`REQ_001.a.b` is not an acceptance criterion" &&
  failsWith " kukw: tests REQ_001.1st" "`REQ_001.1st` is not an acceptance criterion"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: implements REQ_001; checks Spec.foo" "`checks` is written after `tests`, not after `implements`" &&
  failsWith " kukw: tests REQ_001.a; follows Spec.foo" "`follows` is written after `implements`, not after `tests`" &&
  failsWith " kukw: implements REQ_001; uses Spec.foo" "expected `follows` after the semicolon, but found `uses`" &&
  failsWith " kukw: implements REQ_001;" "nothing after the semicolon"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: implements REQ_001; follows" "no declaration after `follows`" &&
  failsWith " kukw: tests REQ_001.a; checks Spec.foo," "an empty declaration" &&
  failsWith " kukw: tests REQ_001.a; checks Spec..foo" "`Spec..foo` is not the full name of a declaration" &&
  failsWith " kukw: tests REQ_001.a; checks Spec.foo bar" "`Spec.foo bar` is not the full name of a declaration" &&
  failsWith " kukw: tests REQ_001.a; checks Spec.«foo»" "`Spec.«foo»` is not the full name of a declaration" &&
  failsWith " kukw: tests REQ_001.a; checks Spec.foo; checks Spec.bar" "more than one semicolon"

-- Every error says that the comment is a malformed trace link.
-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: implement REQ_001" "malformed trace link comment: "
