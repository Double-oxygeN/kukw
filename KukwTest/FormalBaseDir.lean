module

import Kukw.FormalBaseDir
meta import Kukw.FormalBaseDir

/-!
Tests for `Kukw.FormalBaseDir`.

The functions are tested against the spec `FormalBaseDir` in the formal base:
each test checks the claims of the theorems that its `kukw:` comment names after
`checks`, with representative values. How the setting is read from the text of
`kukw.config.toml` is tested in `KukwTest.Config`.
-/

open Kukw.FormalBaseDir

/-- A string value of `formalDir`, as TOML gives it. -/
meta def str (p : String) : Lake.Toml.Value :=
  .string .missing p

/-- A table of `kukw.config.toml` with the value `v` of `formalDir`, or without `formalDir`, and with another key. -/
meta def tableWith (v : Option Lake.Toml.Value) : Lake.Toml.Table :=
  let other := ({} : Lake.Toml.Table).insert `other (str "elsewhere")
  v.elim other (other.insert key ·)

/-- Whether reading the value `v` gives the setting `expected`. -/
meta def readsAs (v : Option Lake.Toml.Value) (expected : Setting) : Bool :=
  match read (tableWith v) with
  | .ok s => s == expected
  | .error _ => false

/-- Whether reading the value `v` gives an error that contains each of `parts`. -/
meta def readsError (v : Option Lake.Toml.Value) (parts : List String) : Bool :=
  match read (tableWith v) with
  | .ok _ => false
  | .error e => parts.all fun part => (e.splitOn part).length > 1

/-! ## Paths -/

-- A path has at least one component: the empty path has one empty component.
-- kukw: tests PROJ_001.accepts_path; checks FormalBaseDir.components_ne_nil
#guard ["formal", "spec/formal", "a/b"].all fun p => (PlainPath.read? p).any (·.components != [])
#guard PlainPath.read? "spec/formal" == some { components := ["spec", "formal"] } && PlainPath.read? "" == none

-- A path is a plain path exactly when no component is empty, `.` or `..`.
-- kukw: tests PROJ_001.accepts_path, PROJ_001.rejects_other_path; checks FormalBaseDir.allowed_of_components, FormalBaseDir.components_of_allowed
#guard ["formal", "spec/formal", "a/b/c", "formal.d", "..a", "a.."].all fun p => (PlainPath.read? p).isSome
#guard ["a//b", "a/", "./formal", "spec/.", "../formal", "spec/../formal", ".."].all fun p => (PlainPath.read? p).isNone

-- An absolute path and the empty path are no plain paths.
-- kukw: tests PROJ_001.rejects_other_path; checks FormalBaseDir.allowed_slash_append, FormalBaseDir.allowed_empty
#guard ["/", "/formal", "/home/formal", ""].all fun p => (PlainPath.read? p).isNone

/-! ## The setting -/

-- Without the setting, the directory is `formal`.
-- kukw: tests PROJ_001.default_dir; checks FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_lookup_none
#guard readsAs none {} && ({} : Setting).dir == "formal" && ({} : Setting).path.components == ["formal"]

-- A plain path in `formalDir` is the directory.
-- kukw: tests PROJ_001.reads_formal_dir; checks FormalBaseDir.formalDir_of_allowed
#guard readsAs (str "spec/formal") { path := { components := ["spec", "formal"] }, set := true }
#guard readsAs (str "formal") { path := { components := ["formal"] }, set := true }
#guard ({ path := { components := ["spec", "formal"] } } : Setting).dir == System.mkFilePath ["spec", "formal"]

-- The path that Kukw passes to the operating system, relative to the root of
-- the project, has exactly the components of the directory of the formal base,
-- each allowed, so the file system resolves it below the root, as the
-- assumption of the spec states, when no directory on the way is a symbolic
-- link. A component may start with `.`.
-- kukw: tests PROJ_001.inside_root; checks FormalBaseDir.inside_root
#guard [none, some (str "formal"), some (str "spec/formal"), some (str ".kukw/formal"),
    some (str "spec/.formal"), some (str "a/..b/c.")].all fun v =>
  match read (tableWith v) with
  | .ok s => s.dir.components == s.path.components && s.path.components != [] && s.path.components.all componentAllowed &&
      ! s.dir.isAbsolute
  | .error _ => false
#guard (read (tableWith none)).toOption.map (·.dir.components) == some ["formal"]
#guard (read (tableWith (some (str "spec/formal")))).toOption.map (·.dir.components) == some ["spec", "formal"]
#guard (read (tableWith (some (str ".kukw/formal")))).toOption.map (·.dir.components) == some [".kukw", "formal"]

-- A text that is no plain path is an error that names the setting and the value.
-- kukw: tests PROJ_001.rejects_other_path, PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_not_allowed
#guard ["", "/abs/formal", "../formal", "spec/../formal", "./formal", "spec/", "spec//formal"].all
  fun p => readsError (str p) ["`formalDir`", p.quote]

-- A value that is not a string is an error.
-- kukw: tests PROJ_001.rejects_other_path, PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_other
#guard [Lake.Toml.Value.integer .missing 3, .boolean .missing true, .array .missing #[str "spec"],
    .table' .missing {}].all
  fun v => readsError v ["`formalDir` must be a string"]

/-! ## Symbolic links -/

/-- The first symbolic link on the way down through `cs` from the root of the project, where the directories `links` are symbolic links. -/
meta def firstLinkAmong (links : List (List String)) (cs : List String) : Option (List String) :=
  Id.run (firstLink (fun p => pure (links.contains p)) [] cs)

-- Without a symbolic link on the way, none is found: links beside the way,
-- and below the directory, are not looked at.
-- kukw: tests PROJ_001.no_symlink; checks FormalBaseDir.firstLink_eq_none_iff
#guard firstLinkAmong [] ["spec", "formal"] == none
#guard firstLinkAmong [["formal"], ["spec", "other"], ["spec", "formal", "Specs"]] ["spec", "formal"] == none

-- A symbolic link on the way, or the directory itself, is found relative to
-- the root, the first one when there are several.
-- kukw: tests PROJ_001.no_symlink; checks FormalBaseDir.firstLink_eq_some
#guard firstLinkAmong [["formal"]] ["formal"] == some ["formal"]
#guard firstLinkAmong [["spec", "formal"]] ["spec", "formal"] == some ["spec", "formal"]
#guard firstLinkAmong [["spec"]] ["spec", "formal"] == some ["spec"]
#guard firstLinkAmong [["spec", "formal"], ["spec"]] ["spec", "formal"] == some ["spec"]
#guard firstLinkAmong [["a", "b"]] ["a", "b", "c", "d"] == some ["a", "b"]
