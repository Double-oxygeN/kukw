module

public import Lake.Toml

/-!
# The directory of the formal base

The setting `formalDir` of `kukw.config.toml`, which `Kukw.Config` reads: the
directory of the formal base, relative to the root of the project, or `formal`
when the setting is missing.
-/

public section

namespace Kukw.FormalBaseDir

open Lean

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

/-- The directory of the formal base that `kukw.config.toml` sets, or the default. -/
structure Setting where
  /-- The components of the directory of the formal base, relative to the root of the project. -/
  path : List String := ["formal"]
  /-- Whether `formalDir` is set in `kukw.config.toml`. -/
  set : Bool := false
  deriving BEq, Repr

/-- The directory of the formal base, relative to the root of the project, such as `formal` or `spec/formal`. -/
def Setting.dir (s : Setting) : System.FilePath :=
  System.mkFilePath s.path

-- kukw: implements PROJ_001; follows FormalBaseDir.formalDir
/--
The directory of the formal base that the value `v` of `formalDir` names, or
`formal` when `formalDir` is missing, or an error that says why `v` is not a
string or not an allowed path, without naming the file.
-/
def read : Option Lake.Toml.Value → Except String Setting
  | none => .ok {}
  | some (.string _ p) =>
    if allowed p then .ok { path := components p, set := true }
    else .error s!"`formalDir` is {p.quote}, but it must be a path relative to the root of the project, of one or more components separated by `/`, none of which is empty, `.` or `..`"
  | some _ => .error "`formalDir` must be a string"

end Kukw.FormalBaseDir
