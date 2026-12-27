module

import Lean.Elab.Command
import Kukw.Config
meta import Lean.Elab.Command
meta import Kukw.Config

/-!
Tests for `Kukw.Config`.

The settings are read from TOML text, as `kukw.config.toml` gives it, and
tested against the specs `FormalBaseDir` and `CodeFiles` in the formal base:
each test checks the claims of the theorems that its `kukw:` comment names after
`checks`, with representative values.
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
  { formalBase := { path := { components := path }, set := true } }

/-! ## The settings -/

-- Without the file, or without a setting, every setting is its default.
-- kukw: tests PROJ_001.default_dir; checks FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_lookup_none
#guard ({} : Config).settings matches .ok { formalBase := { path := { components := ["formal"] }, set := false }, code := #[] }
run_cmd do
  expectSettings "" {}
  expectSettings "# no settings\n" {}

-- An allowed path in `formalDir` is the directory of the formal base.
-- kukw: tests PROJ_001.reads_formal_dir; checks FormalBaseDir.formalDir_of_allowed
run_cmd do
  expectSettings "formalDir = \"spec/formal\"\n" (formalDirSet ["spec", "formal"])
  expectSettings "formalDir = \"formal\"\n" (formalDirSet ["formal"])
  expectSettings "\"formalDir\" = 'requirements'\n" (formalDirSet ["requirements"])
  -- Without a line break at the end.
  expectSettings "formalDir = \"spec/formal\"" (formalDirSet ["spec", "formal"])

/-- The entry of the patterns written as `files`, with the line comment `lineComment`. -/
meta def codeEntry (files : List String) (lineComment : String) : CodeFiles.Entry :=
  { patterns := (files.map fun f => (CodeFiles.readPattern f).get!).toArray, lineComment }

-- Without `code`, no entries, so no files are read.
-- kukw: tests PROJ_002.not_set; checks CodeFiles.codeFiles_nil
#guard ({} : Settings).code.isEmpty
run_cmd do
  expectSettings "formalDir = \"spec\"\n" (formalDirSet ["spec"])

-- Each `[[code]]` table is an entry, with its patterns in the order written and its line comment.
-- kukw: tests PROJ_002.accepts_code; checks CodeFiles.readEntry_of_allowed
run_cmd do
  expectSettings "[[code]]\nfiles = [\"Kukw/**/*.lean\", \"Main.lean\"]\nlineComment = \"--\"\n\n[[code]]\nfiles = [\"src/**/*.py\", \"!src/vendor/**\"]\nlineComment = \"#\"\n"
    { code := #[codeEntry ["Kukw/**/*.lean", "Main.lean"] "--", codeEntry ["src/**/*.py", "!src/vendor/**"] "#"] }
  expectSettings "code = [{ files = [\"a/*.lean\"], lineComment = \"--\" }]\nformalDir = \"spec\""
    { formalBase := { path := { components := ["spec"] }, set := true }, code := #[codeEntry ["a/*.lean"] "--"] }
  expectSettings "code = []\n" {}

/-! ## Errors -/

-- A path that is not allowed is an error that names the file and the value.
-- kukw: tests PROJ_001.rejects_other_path, PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_not_allowed
run_cmd do
  for p in ["", "/abs/formal", "../formal", "spec/../formal", "./formal", "spec/", "spec//formal"] do
    expectError s!"formalDir = {p.quote}\n" ["kukw.config.toml", "`formalDir`", p.quote]

-- A value that is not a string is an error that names the file.
-- kukw: tests PROJ_001.rejects_other_path, PROJ_001.invalid_config; checks FormalBaseDir.formalDir_of_other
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
#guard knownKeys.contains `formalDir && knownKeys.contains `code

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

/-! ## Errors in `code` -/

-- A value of `code` that is not an array of tables is an error that names the file.
-- kukw: tests PROJ_002.rejects_other_code, PROJ_002.invalid_code
run_cmd do
  for v in ["\"src/*.lean\"", "3", "[\"src/*.lean\"]", "{ files = [\"a\"], lineComment = \"--\" }"] do
    expectError s!"code = {v}\n" ["kukw.config.toml", "`code` must be an array of tables"]

-- An entry without `files` or `lineComment`, or with a value of the wrong type, is an error.
-- kukw: tests PROJ_002.rejects_other_code, PROJ_002.invalid_code
run_cmd do
  expectError "[[code]]\nlineComment = \"--\"\n" ["kukw.config.toml", "has no `files`"]
  expectError "[[code]]\nfiles = [\"a\"]\n" ["kukw.config.toml", "has no `lineComment`"]
  expectError "[[code]]\nfiles = \"a\"\nlineComment = \"--\"\n" ["`files` in `code` must be an array of strings"]
  expectError "[[code]]\nfiles = [1]\nlineComment = \"--\"\n" ["`files` in `code` must be an array of strings"]
  expectError "[[code]]\nfiles = [\"a\"]\nlineComment = 1\n" ["`lineComment` in `code` must be a string"]

-- A pattern that is not allowed is an error that names the file and the pattern.
-- kukw: tests PROJ_002.rejects_other_code, PROJ_002.rejects_other_pattern, PROJ_002.invalid_code; checks CodeFiles.readEntry_of_readPattern_none, CodeFiles.components_of_readPattern, CodeFiles.readPattern_of_not_allowed, CodeFiles.readPattern_exclude_of_not_allowed
run_cmd do
  for p in ["", "!", "/abs/*.lean", "../x", "src//a", "src/", "./src", "!../x"] do
    expectError s!"[[code]]\nfiles = [\"ok/*.lean\", {p.quote}]\nlineComment = \"--\"\n"
      ["kukw.config.toml", s!"the pattern {p.quote} in `code` is not allowed"]

-- An entry whose patterns all exclude files, or that has none, is an error.
-- kukw: tests PROJ_002.rejects_other_code, PROJ_002.invalid_code; checks CodeFiles.readEntry_of_all_exclude
run_cmd do
  expectError "[[code]]\nfiles = [\"!a/**\", \"!b\"]\nlineComment = \"--\"\n"
    ["kukw.config.toml", "has no pattern without `!`"]
  expectError "[[code]]\nfiles = []\nlineComment = \"--\"\n" ["kukw.config.toml", "has no pattern without `!`"]

-- A line comment that is empty or has whitespace is an error.
-- kukw: tests PROJ_002.rejects_other_code, PROJ_002.invalid_code; checks CodeFiles.readEntry_of_lineComment, CodeFiles.readEntry_some
run_cmd do
  for c in ["", " ", "-- ", "a b"] do
    expectError s!"[[code]]\nfiles = [\"a\"]\nlineComment = {c.quote}\n"
      ["kukw.config.toml", s!"`lineComment` in `code` is {c.quote}"]

-- A key of an entry other than `files` and `lineComment` is a key that Kukw does not know, reported once.
-- kukw: tests PROJ_001.unknown_keys_warned
run_cmd do
  expectSettings "[[code]]\nfiles = [\"a\"]\nlineComment = \"--\"\nexclude = [\"b\"]\n[[code]]\nfiles = [\"c\"]\nlineComment = \"#\"\nexclude = 1\n"
    { code := #[codeEntry ["a"] "--", codeEntry ["c"] "#"] } #["code.exclude"]
  expectError "[[code]]\nfile = [\"a\"]\nlineComment = \"--\"\n" ["has no `files`"] #["code.file"]
