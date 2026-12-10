module

import Lean.Elab.Command
import Kukw.FormalBaseDir
meta import Lean.Elab.Command
meta import Kukw.FormalBaseDir

/-!
Tests for `Kukw.FormalBaseDir`.

The functions are tested against the spec `FormalBaseDir` in the formal base:
each test checks the claims of the theorems that its `kukw:` comment names after
`checks`, with representative values. The settings are read from TOML text, as
`kukw.config.toml` gives it.
-/

open Kukw.FormalBaseDir

/-- Fails unless `input` gives the keys that Kukw does not know `unknownKeys`. -/
meta def expectUnknownKeys (input : String) (config : Config) (unknownKeys : Array String) :
    Lean.Elab.Command.CommandElabM Unit := do
  unless config.unknownKeys == unknownKeys do
    throwError "{repr input}: expected the unknown keys {unknownKeys}, got {config.unknownKeys}"

/-- Fails unless `input` gives the settings `expected` and the keys that Kukw does not know `unknownKeys`. -/
meta def expectSettings (input : String) (expected : Settings) (unknownKeys : Array String := #[]) :
    Lean.Elab.Command.CommandElabM Unit := do
  let config ← parse input
  match config.settings with
  | .ok s =>
    unless s == expected do
      throwError "{repr input}: expected {repr expected}, got {repr s}"
  | .error e => throwError "{repr input}: expected {repr expected}, got the error {e}"
  expectUnknownKeys input config unknownKeys

/-- Fails unless `input` gives an error that contains each of `parts`, and the keys that Kukw does not know `unknownKeys`. -/
meta def expectError (input : String) (parts : List String) (unknownKeys : Array String := #[]) :
    Lean.Elab.Command.CommandElabM Unit := do
  let config ← parse input
  match config.settings with
  | .ok s => throwError "{repr input}: expected an error, got {repr s}"
  | .error e =>
    for part in parts do
      unless (e.splitOn part).length > 1 do
        throwError "{repr input}: the error does not contain {repr part}: {e}"
  expectUnknownKeys input config unknownKeys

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

/-! ## The directory of the formal base -/

-- Without the file, or without the setting, the directory is `formal`.
-- kukw: tests PROJ_001.formal_dir; checks FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_lookup_none
#guard ({} : Settings).dir == "formal" && ({} : Settings).formalDir == ["formal"]
run_cmd do
  expectSettings "" {}
  expectSettings "# no settings\n" {}

-- An allowed path in `formalDir` is the directory.
-- kukw: tests PROJ_001.formal_dir; checks FormalBaseDir.formalDir_of_allowed
run_cmd do
  expectSettings "formalDir = \"spec/formal\"\n" { formalDir := ["spec", "formal"], formalDirSet := true }
  expectSettings "formalDir = \"formal\"\n" { formalDir := ["formal"], formalDirSet := true }
  expectSettings "\"formalDir\" = 'requirements'\n" { formalDir := ["requirements"], formalDirSet := true }
  -- Without a line break at the end.
  expectSettings "formalDir = \"spec/formal\"" { formalDir := ["spec", "formal"], formalDirSet := true }
#guard ({ formalDir := ["spec", "formal"] } : Settings).dir == System.mkFilePath ["spec", "formal"]

-- A path that is not allowed is an error that names the file and the value.
-- kukw: tests PROJ_001.path_form, PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_not_allowed
run_cmd do
  for p in ["", "/abs/formal", "../formal", "spec/../formal", "./formal", "spec/", "spec//formal"] do
    expectError s!"formalDir = {p.quote}\n" ["kukw.config.toml", "`formalDir`", p.quote]

-- A value that is not a string is an error that names the file.
-- kukw: tests PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_other
run_cmd do
  for v in ["3", "true", "[\"spec\", \"formal\"]", "{ dir = \"spec\" }"] do
    expectError s!"formalDir = {v}\n" ["kukw.config.toml", "`formalDir` must be a string"]
    -- Without a line break at the end.
    expectError s!"formalDir = {v}" ["kukw.config.toml", "`formalDir` must be a string"]

-- Text that is not valid TOML is an error that names the file.
-- kukw: tests PROJ_001.invalid_config
run_cmd do
  for input in ["formalDir = ", "formalDir = \"a\"\nformalDir = \"b\"\n", "formalDir \"a\"\n", "[formalDir\n"] do
    expectError input ["kukw.config.toml", "is not valid TOML"]

/-! ## Keys that Kukw does not know -/

-- Other keys do not change the directory, and are kept as written to be reported.
-- kukw: tests PROJ_001.unknown_keys_ignored, PROJ_001.unknown_keys_warned; checks FormalBaseDir.formalDir_congr, FormalBaseDir.formalDir_cons
run_cmd do
  expectSettings "formaldir = \"spec\"\n" {} #["formaldir"]
  expectSettings "formalDir = \"spec\"\nlater = 1\n[table]\nkey = \"value\"\n"
    { formalDir := ["spec"], formalDirSet := true } #["later", "table"]
  expectSettings "a.b = 1\n\"with space\" = true\nformalDir = \"spec\"\n"
    { formalDir := ["spec"], formalDirSet := true } #["a", "\"with space\""]
  -- Values of every type at the end, without a line break.
  for v in ["1", "1.5", "true", "\"x\"", "[1]", "1979-05-27"] do
    expectSettings s!"formalDir = \"spec\"\nlater = {v}" { formalDir := ["spec"], formalDirSet := true } #["later"]

-- The keys are known also when `formalDir` is wrong, so they are reported with the error.
-- kukw: tests PROJ_001.unknown_keys_warned, PROJ_001.invalid_config
run_cmd do
  expectError "formalDir = 3\nlater = 1\n" ["`formalDir` must be a string"] #["later"]
  expectError "later = 1\nformalDir = \"../x\"\n" ["`formalDir` is \"../x\""] #["later"]
