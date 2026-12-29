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
#guard (readOk? " kukw: follows Spec.a").isSome && (readOk? "Kukw: follows Spec.a").isSome &&
  (readOk? "KUKW: tests REQ_001.a").isSome && (readOk? "\tkukw:follows Spec.a").isSome

-- Other text is not a trace link, and not an error.
-- kukw: tests TRACE_004.not_a_link; checks TraceCommentText.read_eq_none_iff
#guard (TraceComment.parse? " The next number.").isNone && (TraceComment.parse? "").isNone &&
  (TraceComment.parse? " see kukw: follows Spec.a").isNone && (TraceComment.parse? " kukw follows Spec.a").isNone

/-! ## References -/

-- kukw: tests TRACE_004.references, TRACE_004.read; checks TraceCommentText.read_text
#guard readOk? " kukw: tests REQ_001.highest_plus_one, REQ_001.first_is_001" ==
  some { kind := .tests, references := #[`REQ_001.highest_plus_one, `REQ_001.first_is_001] }

-- Whitespace around the items does not matter.
-- kukw: tests TRACE_004.references, TRACE_004.read; checks TraceCommentText.read_text, TraceCommentText.strip_body_of_read
#guard readOk? " kukw: tests REQ_002.a, CORE_1000.b ,REQ_001.c" ==
  some { kind := .tests, references := #[`REQ_002.a, `CORE_1000.b, `REQ_001.c] }

/-! ## Spec declarations -/

-- kukw: tests TRACE_004.spec_declarations, TRACE_004.read; checks TraceCommentText.read_text
#guard readOk? " kukw: follows RequirementIdText.nextNumber" ==
  some { kind := .follows, declarations := #[`RequirementIdText.nextNumber] }

-- kukw: tests TRACE_004.spec_declarations, TRACE_004.read; checks TraceCommentText.read_text, TraceCommentText.strip_body_of_read
#guard readOk? " kukw: follows  RequirementIdText.nextNumber,RequirementIds.show_next " ==
  some { kind := .follows, declarations := #[`RequirementIdText.nextNumber, `RequirementIds.show_next] }

-- kukw: tests TRACE_004.spec_declarations, TRACE_004.read; checks TraceCommentText.read_text, TraceCommentText.strip_body_of_read
#guard readOk? " kukw: tests REQ_001.highest_plus_one;checks RequirementIdText.lt_nextNumber " ==
  some { kind := .tests, references := #[`REQ_001.highest_plus_one],
         declarations := #[`RequirementIdText.lt_nextNumber] }

-- A name of one component, and a name with primes and digits.
-- kukw: tests TRACE_004.spec_declarations; checks TraceCommentText.read_text
#guard (readOk? " kukw: tests REQ_001.a; checks lt_nextNumber, Spec.v2.foo'").map (·.declarations) ==
  some #[`lt_nextNumber, `Spec.v2.foo'] &&
  (readOk? " kukw: follows nextNumber, Spec.v2.foo'").map (·.declarations) == some #[`nextNumber, `Spec.v2.foo']

-- Neither whitespace nor a comma, a semicolon or a dot is a character of an
-- identifier, as the spec of the text of a trace link assumes.
-- kukw: tests TRACE_004.spec_declarations, TRACE_004.malformed
#guard [' ', '\t', '\r', '\n', ',', ';', '.'].all fun c => !Lean.isIdFirst c && !Lean.isIdRest c

/-! ## The end of ranges -/

-- kukw: tests TRACE_004.range_end, TRACE_004.read; checks TraceCommentText.read_eq_rangeEnd_iff, TraceCommentText.read_text
#guard readOk? " kukw: end" == some { kind := .rangeEnd } &&
  readOk? "KUKW:end \r" == some { kind := .rangeEnd }

-- kukw: tests TRACE_004.range_end, TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_rangeEnd_iff, TraceCommentText.read_eq_error
#guard failsWith " kukw: end REQ_001.a" "`end` stands alone: nothing comes after it" &&
  failsWith " kukw: end; follows Spec.foo" "`end` stands alone" && failsWith " kukw: end;" "`end` stands alone" &&
  failsWith " kukw: End" "unknown kind `End`: expected `follows`, `tests` or `end`"

/-! ## Errors -/

-- A trace link of a wrong form is read into an error, which says what is wrong.

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: follow Spec.a" "unknown kind `follow`: expected `follows`, `tests` or `end`" &&
  failsWith " kukw: Tests REQ_001.a" "unknown kind `Tests`" && failsWith " kukw:" "no kind" &&
  failsWith " kukw: implements REQ_001.a; follows Spec.a" "unknown kind `implements`"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: tests" "no reference after `tests`" &&
  failsWith " kukw: tests ; checks Spec.foo" "no reference after `tests`" &&
  failsWith " kukw: tests REQ_001.a,, REQ_002.b" "an empty reference" &&
  failsWith " kukw: tests REQ_001.a," "an empty reference"

-- A requirement alone does not say which part of it the test checks.
-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: tests REQ_001" "`REQ_001` is not an acceptance criterion: `tests` names criteria, such as `REQ_001.name`" &&
  failsWith " kukw: tests used_id" "`used_id` is not an acceptance criterion" &&
  failsWith " kukw: tests REQ_1.a" "`REQ_1.a` is not an acceptance criterion" &&
  failsWith " kukw: tests REQ_001.a.b" "`REQ_001.a.b` is not an acceptance criterion" &&
  failsWith " kukw: tests REQ_001.a REQ_002.b" "`REQ_001.a REQ_002.b` is not an acceptance criterion" &&
  failsWith " kukw: tests REQ_001.1st" "`REQ_001.1st` is not an acceptance criterion"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: tests REQ_001.a; follows Spec.foo" "expected `checks` after the semicolon, but found `follows`" &&
  failsWith " kukw: tests REQ_001.a;" "nothing after the semicolon: expected `checks`" &&
  failsWith " kukw: follows Spec.foo; checks Spec.bar" "a semicolon after `follows`" &&
  failsWith " kukw: follows Spec.foo;" "a semicolon after `follows`"

-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: follows" "no declaration after `follows`" &&
  failsWith " kukw: follows Spec.foo," "an empty declaration after `follows`" &&
  failsWith " kukw: follows Spec.foo bar" "`Spec.foo bar` is not the full name of a declaration" &&
  failsWith " kukw: tests REQ_001.a; checks" "no declaration after `checks`" &&
  failsWith " kukw: tests REQ_001.a; checks Spec..foo" "`Spec..foo` is not the full name of a declaration" &&
  failsWith " kukw: tests REQ_001.a; checks Spec.«foo»" "`Spec.«foo»` is not the full name of a declaration" &&
  failsWith " kukw: tests REQ_001.a; checks Spec.foo; checks Spec.bar" "more than one semicolon"

-- Every error says that the comment is a malformed trace link.
-- kukw: tests TRACE_004.malformed, TRACE_004.malformed_message; checks TraceCommentText.read_eq_error, TraceCommentText.strip_body_of_read
#guard failsWith " kukw: follow Spec.a" "malformed trace link comment: "
