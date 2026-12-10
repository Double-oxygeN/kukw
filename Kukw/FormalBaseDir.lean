module

public import Lake.Toml

/-!
# The directory of the formal base

Where the `kukw` commands that read the formal base of a project find it: in
the directory that the setting `formalDir` of the file `kukw.config.toml` at
the root of the project names, or in `formal/` when the file or the setting is
missing. Keys that Kukw does not know are accepted, so that a file written for
a later version of Kukw can still be read, and reported as warnings.
-/

public section

namespace Kukw.FormalBaseDir

open Lean

/-- The file of the settings of a project, at its root. -/
def configFile : System.FilePath := "kukw.config.toml"

/-- The key of the setting that names the directory of the formal base. -/
def key : Name := `formalDir

-- kukw: implements PROJ_001; follows FormalBaseDir.components
/-- The components of a path: its text split at each `/`, such as `["spec", "formal"]` for `spec/formal`. -/
def components (p : String) : List String :=
  p.splitOn "/"

-- kukw: implements PROJ_001; follows FormalBaseDir.componentAllowed
/-- Whether a component may stand in `formalDir`: it is not empty, `.` or `..`. -/
def componentAllowed (c : String) : Bool :=
  c != "" && c != "." && c != ".."

-- kukw: implements PROJ_001; follows FormalBaseDir.allowed
/-- Whether `formalDir` may be the path `p`: every component of it is allowed. -/
def allowed (p : String) : Bool :=
  (components p).all componentAllowed

/-- The settings of a project that Kukw reads from `kukw.config.toml`. -/
structure Settings where
  /-- The components of the directory of the formal base, relative to the root of the project. -/
  formalDir : List String := ["formal"]
  /-- Whether `formalDir` is set in `kukw.config.toml`. -/
  formalDirSet : Bool := false
  deriving BEq, Repr

/-- The directory of the formal base, relative to the root of the project, such as `formal` or `spec/formal`. -/
def Settings.dir (s : Settings) : System.FilePath :=
  System.mkFilePath s.formalDir

/--
What Kukw reads from `kukw.config.toml`: the settings, or why they are wrong,
and the keys that Kukw does not know, which are known also when a setting is
wrong.
-/
structure Config where
  /-- The settings, or an error that names the file and says what is wrong. -/
  settings : Except String Settings := .ok {}
  /-- The keys of `kukw.config.toml` that Kukw does not know, as they are written in TOML. -/
  unknownKeys : Array String := #[]

-- kukw: implements PROJ_001; follows FormalBaseDir.formalDir
/--
The settings given by the table `t` of `kukw.config.toml`: the directory of the
formal base that `formalDir` names, or `formal` when it is missing, or an error
that says why `formalDir` is not a string or not an allowed path. The keys
other than `formalDir` are given in either case.
-/
def ofTable (t : Lake.Toml.Table) : Config :=
  let unknownKeys := (t.keys.filter (· != key)).map Lake.Toml.ppKey
  let settings : Except String Settings := match t.find? key with
    | none => .ok {}
    | some (.string _ p) =>
      if allowed p then .ok { formalDir := components p, formalDirSet := true }
      else .error s!"{configFile}: `formalDir` is {p.quote}, but it must be a path relative to the root of the project, of one or more components separated by `/`, none of which is empty, `.` or `..`"
    | some _ => .error s!"{configFile}: `formalDir` must be a string"
  { settings, unknownKeys }

-- kukw: implements PROJ_001
/--
What the text `input` of `kukw.config.toml` gives. Text that is not valid TOML
gives an error that names the file and says what is wrong, and no keys.

The text is read with a line break at its end. Lake's TOML parser rejects an
integer at the very end of its input, so a valid file whose last line ends in
an integer without a line break would otherwise be an error.
-/
def parse (input : String) : BaseIO Config := do
  let input := if input.endsWith "\n" then input else input ++ "\n"
  let ictx := Parser.mkInputContext input configFile.toString
  match ← (Lake.Toml.loadToml ictx).toBaseIO with
  | .ok t => return ofTable t
  | .error log =>
    let messages ← log.toList.mapM (·.toString)
    return { settings := .error s!"{configFile} is not valid TOML:\n{(String.join messages).trimAsciiEnd}" }

-- kukw: implements PROJ_001
/--
What `kukw.config.toml` in the working directory, the root of the project,
gives, or the defaults when there is no such file. It does not look for the
file in the directories above.
-/
def load : IO Config := do
  unless ← configFile.pathExists do
    return {}
  let input ← try IO.FS.readFile configFile
    catch e => return { settings := .error s!"cannot read {configFile}: {e}" }
  parse input

end Kukw.FormalBaseDir
