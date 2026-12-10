module

import Kukw.OLeanHeader
meta import Kukw.OLeanHeader

/-!
Tests for `Kukw.OLeanHeader`.

The headers are written by hand in the layout that Lean writes; the versions and
the commits in them are fictional.
-/

open Kukw.OLeanHeader

/-- A header of the format `2`: the marker, the format, the flags, and `version` and `githash`, each padded with zero bytes to its width. -/
meta def header (version githash : String) (format : UInt8 := 2) : ByteArray :=
  let pad (text : String) (width : Nat) := text.toUTF8 ++ ⟨Array.replicate (width - text.utf8ByteSize) 0⟩
  "olean".toUTF8 ++ ⟨#[format, 1]⟩ ++ pad version 33 ++ pad githash 40

-- The version and the commit are read up to their padding.
-- kukw: tests REQ_001.lean_version, TRACE_003.lean_version
#guard read (header "4.35.0" "0123456789abcdef0123456789abcdef01234567") ==
  .olean { version := "4.35.0", githash := "0123456789abcdef0123456789abcdef01234567" }

-- The bytes after the header do not change what is read.
-- kukw: tests REQ_001.lean_version, TRACE_003.lean_version
#guard read (header "4.0.0-rc1" "abc" ++ ⟨#[1, 2, 3]⟩) == .olean { version := "4.0.0-rc1", githash := "abc" }

-- A header of another format, or cut short, does not say which Lean wrote it.
-- kukw: tests REQ_001.lean_version, TRACE_003.lean_version
#guard read (header "4.35.0" "abc" (format := 3)) == .otherFormat &&
  read ((header "4.35.0" "abc").extract 0 50) == .otherFormat

-- A file that does not start with the marker is not an `.olean` file.
-- kukw: tests REQ_001.lean_version, TRACE_003.lean_version
#guard read "oleam".toUTF8 == .notOLean && read ByteArray.empty == .notOLean

-- A build is named by its version, and by its commit too when the versions are the same.
-- kukw: tests REQ_001.lean_version, TRACE_003.lean_version
#guard describe { version := "4.36.0", githash := "abc" } { version := "4.35.0", githash := "abc" } == "Lean 4.36.0" &&
  describe { version := "4.35.0", githash := "abc" } { version := "4.35.0", githash := "def" } == "Lean 4.35.0 (commit abc)"
