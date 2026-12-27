module

public import Kukw.FormalBaseDir
public import Kukw.CodeFiles

/-!
# The settings of a project

What the `kukw` commands read from the file `kukw.config.toml` at the root of
the project, where every setting of a project is kept. Each setting is read by
the module of its own, such as `Kukw.FormalBaseDir` for `formalDir` and
`Kukw.CodeFiles` for `code`, and a setting that the file leaves out is its
default. Keys that Kukw does not know are accepted, so that a file written for a
later version of Kukw can still be read, and reported as warnings.

To add a setting, add its key to `knownKeys`, a field to `Settings`, and its
reading to `ofTable`.
-/

public section

namespace Kukw

open Lean

/-- The file of the settings of a project, at its root. -/
def Config.file : System.FilePath := "kukw.config.toml"

/-- The keys of `kukw.config.toml` that Kukw knows. -/
def Config.knownKeys : List Name := [FormalBaseDir.key, CodeFiles.key]

/-- The settings of a project that Kukw reads from `kukw.config.toml`, each its default when it is missing. -/
structure Config.Settings where
  /-- The directory of the formal base, from `formalDir`. -/
  formalBase : FormalBaseDir.Setting := {}
  /-- The entries of `code`, which name the files of the implementation and the tests: none when it is missing. -/
  code : Array CodeFiles.Entry := #[]
  deriving BEq, Repr

/--
What Kukw reads from `kukw.config.toml`: the settings, or why they are wrong,
and the keys that Kukw does not know, which are known also when a setting is
wrong.
-/
structure Config where
  /-- The settings, or an error that names the file and says what is wrong. -/
  settings : Except String Config.Settings := .ok {}
  /-- The keys of `kukw.config.toml` that Kukw does not know, as they are written in TOML, such as `formal` or `code.file`. -/
  unknownKeys : Array String := #[]

namespace Config

-- kukw: implements PROJ_001.unknown_keys_ignored, PROJ_001.unknown_keys_warned; follows FormalBaseDir.formalDir_congr
/--
What the table `t` of `kukw.config.toml` gives: the settings that its keys set,
or an error that names the file and says why a setting is wrong, and the keys
that Kukw does not know, in either case: the keys other than those of
`knownKeys`, and those of the entries of `code` other than `files` and
`lineComment`.
-/
def ofTable (t : Lake.Toml.Table) : Config :=
  let unknownKeys := (t.keys.filter (! knownKeys.contains ·)).map Lake.Toml.ppKey ++
    CodeFiles.unknownKeys (t.find? CodeFiles.key)
  let settings : Except String Settings := do
    let formalBase ← (FormalBaseDir.read (t.find? FormalBaseDir.key)).mapError (s!"{file}: {·}")
    let code ← (CodeFiles.read (t.find? CodeFiles.key)).mapError (s!"{file}: {·}")
    return { formalBase, code }
  { settings, unknownKeys }

-- kukw: implements PROJ_001.invalid_config
/--
What the text `input` of `kukw.config.toml` gives. Text that is not valid TOML
gives an error that names the file and says what is wrong, and no keys.

The text is read with a line break at its end. Lake's TOML parser rejects an
integer at the very end of its input, so a valid file whose last line ends in
an integer without a line break would otherwise be an error.
-/
def parse (input : String) : BaseIO Config := do
  let input := if input.endsWith "\n" then input else input ++ "\n"
  let ictx := Parser.mkInputContext input file.toString
  match ← (Lake.Toml.loadToml ictx).toBaseIO with
  | .ok t => return ofTable t
  | .error log =>
    let messages ← log.toList.mapM (·.toString)
    return { settings := .error s!"{file} is not valid TOML:\n{(String.join messages).trimAsciiEnd}" }

-- kukw: implements PROJ_001.unreadable_config
/--
An error without the file that it names. Lean prints that file on a line of its
own, after the message, so a message that names the file itself uses this error
instead. `noFileOrDirectory` and `interrupted`, whose file is not optional,
become `otherError` with the same gist; `interrupted` loses its details, the
text of the error of the OS.
-/
def withoutFile : IO.Error → IO.Error
  | .alreadyExists _ code details => .alreadyExists none code details
  | .invalidArgument _ code details => .invalidArgument none code details
  | .permissionDenied _ code details => .permissionDenied none code details
  | .resourceExhausted _ code details => .resourceExhausted none code details
  | .inappropriateType _ code details => .inappropriateType none code details
  | .noSuchThing _ code details => .noSuchThing none code details
  | .noFileOrDirectory _ code _ => .otherError code "no such file or directory"
  | .interrupted _ code _ => .otherError code "interrupted system call"
  | e => e

-- kukw: implements PROJ_001.no_formal_base, PROJ_003.other_reason
/--
Whether the path `p` exists, following symbolic links. Unlike
`System.FilePath.pathExists`, which is `false` for every error, it throws the
error when it cannot tell, such as without the permission to search a directory
on the way to `p`. A path below a file, and a symbolic link to nothing, do not
exist.
-/
def pathExists (p : System.FilePath) : IO Bool := do
  try
    discard p.metadata
    return true
  catch
    | .noFileOrDirectory .. | .inappropriateType .. => return false
    | e => throw e

-- kukw: implements PROJ_001.unreadable_config, PROJ_003.other_reason
/--
Whether the file `p`, which a project may leave out, exists. Unlike
`pathExists`, it throws an error when `p` is a symbolic link to nothing: the
project has such a file, and it cannot be read.
-/
def optionalFileExists (p : System.FilePath) : IO Bool := do
  if ← pathExists p then
    return true
  match ← p.symlinkMetadata.toBaseIO with
  | .ok _ => throw <| IO.userError "it is a symbolic link to a file that does not exist"
  | .error _ => return false

-- kukw: implements PROJ_001.unreadable_config, PROJ_001.every_command
/--
What `kukw.config.toml` in the working directory, the root of the project,
gives, or the defaults when there is no such file. It does not look for the
file in the directories above.
-/
def load : IO Config := do
  let input ← try
      unless ← optionalFileExists file do
        return {}
      IO.FS.readFile file
    catch e => return { settings := .error s!"cannot read {file}: {withoutFile e}" }
  parse input

end Config

end Kukw
