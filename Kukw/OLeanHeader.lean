module

/-!
# The header of an `.olean` file

Lean writes at the start of each `.olean` file which Lean wrote it: its version
and the commit of Lean that it was built from. A program reads an `.olean` file
only when it was built with the same Lean, so `kukw` reads the header to say
which Lean a module of the formal base was built with when it cannot read it.

The header starts with the marker `olean`, one byte for the format of the
header, which is `2`, and one byte of flags. The version follows in 33 bytes and
the commit in 40 bytes, each padded with zero bytes to the right.
-/

public section

namespace Kukw.OLeanHeader

-- kukw: implements PROJ_003.lean_version
/-- A build of Lean: its version, such as `4.35.0`, and the commit of Lean that it was built from. -/
structure LeanBuild where
  /-- The version, such as `4.35.0`. -/
  version : String
  /-- The commit of Lean, as a hexadecimal hash. -/
  githash : String
  deriving BEq, Repr, Inhabited

-- kukw: implements PROJ_003.lean_version
/-- The build of Lean that `kukw` was built with. -/
def current : LeanBuild := { version := Lean.versionString, githash := Lean.githash }

-- kukw: implements PROJ_003.lean_version
/-- What the start of a file says about the Lean that wrote it. -/
inductive Header where
  /-- An `.olean` header of the format that `read` knows, written by the build `build`. -/
  | olean (build : LeanBuild)
  /-- An `.olean` header of another format, written by a Lean that is not `current`. -/
  | otherFormat
  /-- Not an `.olean` file. -/
  | notOLean
  deriving BEq, Repr, Inhabited

-- kukw: implements PROJ_003.lean_version
/-- The number of bytes at the start of an `.olean` file that `read` needs. -/
def size : Nat := 80

/-- The text of the bytes of `bytes` from `start` to `stop`, up to the first zero byte. -/
private def field (bytes : ByteArray) (start stop : Nat) : Option String :=
  String.fromUTF8? ⟨(bytes.extract start stop).data.takeWhile (· != 0)⟩

-- kukw: implements PROJ_003.lean_version
/-- What the first `size` bytes `bytes` of a file say about the Lean that wrote it. -/
def read (bytes : ByteArray) : Header :=
  if bytes.size < 6 || bytes.extract 0 5 != "olean".toUTF8 then .notOLean
  else if bytes[5]! != 2 || bytes.size < size then .otherFormat
  else match field bytes 7 40, field bytes 40 80 with
    | some version, some githash => .olean { version, githash }
    | _, _ => .otherFormat

-- kukw: implements PROJ_003.lean_version
/--
The build `build` as a message names it next to the build `other`: its Lean
version, and its commit too when the versions are the same, so that the two
differ.
-/
def describe (build other : LeanBuild) : String :=
  if build.version == other.version then s!"Lean {build.version} (commit {build.githash})"
  else s!"Lean {build.version}"

end Kukw.OLeanHeader

end
