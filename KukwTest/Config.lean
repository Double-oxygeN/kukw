module

import Lean.Elab.Command
import Kukw.Config
meta import Lean.Elab.Command
meta import Kukw.Config

/-!
Tests for `Kukw.Config`.

The settings are read from TOML text, as `kukw.config.toml` gives it, and
tested against the spec `FormalBaseDir` in the formal base: each test checks the
claims of the theorems that its `kukw:` comment names after `checks`, with
representative values.
-/

open Kukw Kukw.Config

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

/-- The settings with the directory of the formal base `path`, set by `formalDir`. -/
meta def formalDirSet (path : List String) : Settings :=
  { formalBase := { path, set := true } }

/-! ## The settings -/

-- Without the file, or without a setting, every setting is its default.
-- kukw: tests PROJ_001.formal_dir; checks FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_lookup_none
#guard ({} : Config).settings matches .ok { formalBase := { path := ["formal"], set := false } }
run_cmd do
  expectSettings "" {}
  expectSettings "# no settings\n" {}

-- An allowed path in `formalDir` is the directory of the formal base.
-- kukw: tests PROJ_001.formal_dir; checks FormalBaseDir.formalDir_of_allowed
run_cmd do
  expectSettings "formalDir = \"spec/formal\"\n" (formalDirSet ["spec", "formal"])
  expectSettings "formalDir = \"formal\"\n" (formalDirSet ["formal"])
  expectSettings "\"formalDir\" = 'requirements'\n" (formalDirSet ["requirements"])
  -- Without a line break at the end.
  expectSettings "formalDir = \"spec/formal\"" (formalDirSet ["spec", "formal"])

/-! ## Errors -/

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

-- An error of reading the file does not name the file again, after the message
-- that names it.
#guard (withoutFile (.permissionDenied (some "kukw.config.toml") 13 "permission denied")).toString
  == "permission denied (error code: 13)"
#guard (withoutFile (.noFileOrDirectory "kukw.config.toml" 2 "")).toString
  == "no such file or directory (error code: 2)"
#guard (withoutFile (.inappropriateType (some "kukw.config.toml") 21 "is a directory")).toString
  == "inappropriate type (error code: 21, is a directory)"
#guard (withoutFile (.userError "oops")).toString == "oops"

/-! ## Keys that Kukw does not know -/

-- The keys of the settings are known.
#guard knownKeys.contains `formalDir

-- Other keys do not change the settings, and are kept as written to be reported.
-- kukw: tests PROJ_001.unknown_keys_ignored, PROJ_001.unknown_keys_warned; checks FormalBaseDir.formalDir_congr, FormalBaseDir.formalDir_cons
run_cmd do
  expectSettings "formaldir = \"spec\"\n" {} #["formaldir"]
  expectSettings "formalDir = \"spec\"\nlater = 1\n[table]\nkey = \"value\"\n"
    (formalDirSet ["spec"]) #["later", "table"]
  expectSettings "a.b = 1\n\"with space\" = true\nformalDir = \"spec\"\n"
    (formalDirSet ["spec"]) #["a", "\"with space\""]
  -- Values of every type at the end, without a line break.
  for v in ["1", "1.5", "true", "\"x\"", "[1]", "1979-05-27"] do
    expectSettings s!"formalDir = \"spec\"\nlater = {v}" (formalDirSet ["spec"]) #["later"]

-- The keys are known also when a setting is wrong, so they are reported with the error.
-- kukw: tests PROJ_001.unknown_keys_warned, PROJ_001.invalid_config
run_cmd do
  expectError "formalDir = 3\nlater = 1\n" ["`formalDir` must be a string"] #["later"]
  expectError "later = 1\nformalDir = \"../x\"\n" ["`formalDir` is \"../x\""] #["later"]
