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

/-- Whether reading the value `v` gives the setting `expected`. -/
meta def readsAs (v : Option Lake.Toml.Value) (expected : Setting) : Bool :=
  match read v with
  | .ok s => s == expected
  | .error _ => false

/-- Whether reading the value `v` gives an error that contains each of `parts`. -/
meta def readsError (v : Option Lake.Toml.Value) (parts : List String) : Bool :=
  match read v with
  | .ok _ => false
  | .error e => parts.all fun part => (e.splitOn part).length > 1

/-! ## Paths -/

-- A path has at least one component: the empty path has one empty component.
-- kukw: tests PROJ_001.path_form; checks FormalBaseDir.components_ne_nil
#guard ["", "formal", "spec/formal", "/", "a//b"].all fun p => components p != []
#guard components "spec/formal" == ["spec", "formal"] && components "" == [""] &&
  components "/a" == ["", "a"] && components "a/" == ["a", ""]

-- A path is allowed exactly when no component is empty, `.` or `..`.
-- kukw: tests PROJ_001.path_form; checks FormalBaseDir.allowed_iff
#guard ["formal", "spec/formal", "a/b/c", "formal.d", "..a", "a.."].all allowed
#guard ["a//b", "a/", "./formal", "spec/.", "../formal", "spec/../formal", ".."].all (! allowed ·)

-- An absolute path and the empty path are not allowed.
-- kukw: tests PROJ_001.path_form; checks FormalBaseDir.allowed_slash_append, FormalBaseDir.allowed_empty
#guard ["/", "/formal", "/home/formal"].all (! allowed ·) && ! allowed ""

/-! ## The setting -/

-- Without the setting, the directory is `formal`.
-- kukw: tests PROJ_001.formal_dir; checks FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_lookup_none
#guard readsAs none {} && ({} : Setting).dir == "formal" && ({} : Setting).path == ["formal"]

-- An allowed path in `formalDir` is the directory.
-- kukw: tests PROJ_001.formal_dir; checks FormalBaseDir.formalDir_of_allowed
#guard readsAs (str "spec/formal") { path := ["spec", "formal"], set := true }
#guard readsAs (str "formal") { path := ["formal"], set := true }
#guard ({ path := ["spec", "formal"] } : Setting).dir == System.mkFilePath ["spec", "formal"]

-- A path that is not allowed is an error that names the setting and the value.
-- kukw: tests PROJ_001.path_form, PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_not_allowed
#guard ["", "/abs/formal", "../formal", "spec/../formal", "./formal", "spec/", "spec//formal"].all
  fun p => readsError (str p) ["`formalDir`", p.quote]

-- A value that is not a string is an error.
-- kukw: tests PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_other
#guard [Lake.Toml.Value.integer .missing 3, .boolean .missing true, .array .missing #[str "spec"],
    .table' .missing {}].all
  fun v => readsError v ["`formalDir` must be a string"]
