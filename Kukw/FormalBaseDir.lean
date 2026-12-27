module

public import Lake.Toml

/-!
# The directory of the formal base

The setting `formalDir` of `kukw.config.toml`, which `Kukw.Config` reads: the
directory of the formal base, relative to the root of the project, or `formal`
when the setting is missing. Kukw does not read the formal base through a
symbolic link: `firstLink` finds one on the way to the directory.
-/

public section

namespace Kukw.FormalBaseDir

open Lean

/-- The key of the setting that names the directory of the formal base. -/
def key : Name := `formalDir

-- kukw: implements plain_path; follows FormalBaseDir.components
/-- The components of a path: its text split at each `/`, such as `["spec", "formal"]` for `spec/formal`. -/
def components (p : String) : List String :=
  p.splitOn "/"

-- kukw: implements PROJ_001.rejects_other_path, PROJ_002.rejects_other_pattern; follows FormalBaseDir.components_of_allowed, CodeFiles.components_of_readPattern
/-- Whether a component may stand in `formalDir`: it is not empty, `.` or `..`. -/
def componentAllowed (c : String) : Bool :=
  c != "" && c != "." && c != ".."

-- kukw: implements PROJ_001.accepts_path, PROJ_001.rejects_other_path; follows FormalBaseDir.allowed_of_components, FormalBaseDir.components_of_allowed
/-- Whether `formalDir` may be the path `p`: every component of it is allowed. -/
def allowed (p : String) : Bool :=
  (components p).all componentAllowed

/-- The directory of the formal base that `kukw.config.toml` sets, or the default. -/
structure Setting where
  -- kukw: implements formal_base_dir; follows FormalBaseDir.formalDir
  /-- The components of the directory of the formal base, relative to the root of the project. -/
  path : List String := ["formal"]
  /-- Whether `formalDir` is set in `kukw.config.toml`. -/
  set : Bool := false
  deriving BEq, Repr

/-- The directory of the formal base, relative to the root of the project, such as `formal` or `spec/formal`. -/
def Setting.dir (s : Setting) : System.FilePath :=
  System.mkFilePath s.path

-- kukw: implements PROJ_001.no_symlink; follows FormalBaseDir.firstLink_eq_some, FormalBaseDir.firstLink_eq_none_iff
/--
The first directory on the way from the directory `d` down through the
components `cs` that `isLink` says is a symbolic link, or `none` when there is
none.
-/
def firstLink [Monad m] (isLink : List String → m Bool) (d : List String) :
    List String → m (Option (List String))
  | [] => pure none
  | c :: cs => do
    if ← isLink (d ++ [c]) then
      return some (d ++ [c])
    firstLink isLink (d ++ [c]) cs

-- kukw: implements PROJ_001.symlink_rejected
/--
Whether the path with the components `p`, relative to the working directory, is
a symbolic link, without following it. A path that does not exist or cannot be
looked at is not one: that the directory then has no formal base, or cannot be
read, is found and reported when the formal base is looked for in it.
-/
def isSymlink (p : List String) : IO Bool := do
  try
    return (← (System.mkFilePath p).symlinkMetadata).type == .symlink
  catch _ =>
    return false

-- kukw: implements PROJ_001.no_symlink; follows FormalBaseDir.readDir_eq_some_iff
/--
The first directory on the way from the working directory, the root of the
project, to the directory of the formal base of `s` that is a symbolic link,
including that directory itself, as the components of its path relative to the
root, or `none` when there is none.
-/
def Setting.symlink? (s : Setting) : IO (Option (List String)) :=
  firstLink isSymlink [] s.path

-- kukw: implements PROJ_001.reads_formal_dir, PROJ_001.default_dir, PROJ_001.rejects_other_path, PROJ_001.inside_root; follows FormalBaseDir.formalDir_of_allowed, FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_not_allowed, FormalBaseDir.formalDir_of_other, FormalBaseDir.inside_root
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
