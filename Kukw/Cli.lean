module

import Lean
import Kukw.Version
import Kukw.AxiomCheck
import Kukw.NextId
import Kukw.LinkCheck
import Kukw.OLeanHeader
import Kukw.Config
import Kukw.CodeFiles
import Kukw.TraceCommentCheck
import Kukw.RequirementView

/-!
# The `kukw` command

The subcommands of the `kukw` command, which `Main.lean` runs. They are kept in
the library, so that the tests of this package check their axioms.
-/

open Lean

namespace Kukw.Cli

/-- The usage message of the `kukw` command. -/
def usage : String := "usage: kukw --version
       kukw check-axioms
       kukw check-links
       kukw next-id <area>
       kukw show-requirements (<ID>... | --all) [--color | --no-color]"

-- kukw: implements PROJ_001.no_formal_base, PROJ_001.no_default_base, PROJ_003.other_reason
/--
Whether the directory `dir` has a formal base: the Lake package of one. Throws
the error when it cannot tell, such as without the permission to search `dir`.

It looks for the files in the order of Lake, which uses `lakefile.lean` when
both exist. Lake takes a `lakefile.lean` that it cannot look at as missing and
uses `lakefile.toml`, which may give another build, so that is an error here
also when `lakefile.toml` exists.
-/
def hasFormalBase (dir : System.FilePath) : IO Bool := do
  if ← Kukw.Config.pathExists (dir / "lakefile.lean") then
    return true
  Kukw.Config.pathExists (dir / "lakefile.toml")

-- kukw: implements PROJ_001.symlink_rejected, PROJ_001.no_formal_base, PROJ_001.no_default_base, PROJ_001.unknown_keys_warned, PROJ_001.invalid_config, PROJ_001.unreadable_config, PROJ_001.every_command, PROJ_002.invalid_code, PROJ_003.other_reason
/--
The settings of the project whose root is the working directory, as
`kukw.config.toml` there sets them, with the directory of the formal base,
`formal` by default. Prints a warning on standard error for each key of the
file that Kukw does not know. When the file is wrong, the directory or a
directory on the way to it is a symbolic link, or the directory has no formal
base or cannot be searched for one, prints why on standard error, for the
subcommand `command`, and returns the exit code instead.
-/
def findFormalBase (command : String) : IO (Except UInt32 Kukw.Config.Settings) := do
  let config ← Kukw.Config.load
  for key in config.unknownKeys do
    IO.eprintln s!"kukw {command}: warning: {Kukw.Config.file}: unknown key `{key}` is ignored"
  let settings ← match config.settings with
    | .ok settings => pure settings
    | .error message =>
      IO.eprintln s!"kukw {command}: {message}"
      return .error 1
  let dir := settings.formalBase.dir
  if let some link ← settings.formalBase.symlink? then
    IO.eprintln s!"kukw {command}: {System.mkFilePath link} is a symbolic link, and kukw does not read the formal base in {dir}/ through a symbolic link"
    return .error 1
  let found ← try hasFormalBase dir
    catch e =>
      IO.eprintln s!"kukw {command}: cannot read the formal base in {dir}/: {Kukw.Config.withoutFile e}"
      return .error 1
  unless found do
    if settings.formalBase.set then
      IO.eprintln s!"kukw {command}: the directory {dir}/ that `formalDir` in {Kukw.Config.file} sets has no formal base"
    else
      IO.eprintln s!"kukw {command}: no formal base in {dir}/ of the working directory\nRun it at the root of the project."
    return .error 1
  return .ok settings

-- kukw: implements PROJ_003.reads_last_build, PROJ_003.other_reason
/--
The search path of the formal base in the directory `dir`, as `lake env` gives it:
the build directories of the package and its dependencies, and the library of
its toolchain. It builds nothing.

`LEAN_PATH` is cleared for `lake`, so that a `kukw` run by `lake exe` in
another package does not pass on the search path of that package, to which
`lake env` would add its own. `ELAN_TOOLCHAIN` is cleared, so that elan picks
the toolchain of `dir` when `lake` is elan's proxy. Under `lake exe`, the
`lake` that runs is that of the toolchain of the other package, which comes
first in `PATH`; the toolchains of the two packages are expected to match.
-/
def formalSearchPath (dir : System.FilePath) : IO (Except String System.SearchPath) := do
  let out ← try
      IO.Process.output {
        cmd := "lake", args := #["env"], cwd := dir,
        env := #[("LEAN_PATH", none), ("ELAN_TOOLCHAIN", none)] }
    catch e =>
      return .error s!"cannot run `lake env` in {dir}: {e}"
  if out.exitCode != 0 then
    return .error s!"`lake env` failed in {dir}:\n{out.stderr}"
  match (out.stdout.splitOn "\n").find? (·.startsWith "LEAN_PATH=") with
  | some line => return .ok (System.SearchPath.parse (line.drop "LEAN_PATH=".length).toString)
  | none => return .error s!"`lake env` in {dir} gave no LEAN_PATH"

-- kukw: implements PROJ_003.not_built, PROJ_003.lean_version, PROJ_003.other_reason
/-- Why the modules of the formal base cannot be read. -/
inductive Unreadable where
  /-- A module has no build. -/
  | notBuilt
  /-- A module was built with another Lean than `kukw`: with `build`, if its header says which. -/
  | otherLean (build : Option Kukw.OLeanHeader.LeanBuild)
  /-- Whether the module `mod` has a build cannot be told, because of `error`, such as without the permission to search its directory. -/
  | inaccessible (mod : Name) (error : IO.Error)

-- kukw: implements PROJ_003.not_built, PROJ_003.other_reason
/--
The `.olean` file of the module `mod` in the search path `path`, or `none` when
it has no build. Unlike `Lean.SearchPath.findModuleWithExt`, which takes what it
cannot look at as missing, it throws the error when it finds no build and cannot
tell whether there is one.
-/
def findOLean (path : Lean.SearchPath) (mod : Name) : IO (Option System.FilePath) := do
  if let some file ← path.findWithExt "olean" mod then
    return if ← Kukw.Config.pathExists file then some file else none
  for dir in path do
    let package := dir / mod.getRoot.toString (escape := false)
    discard <| Kukw.Config.pathExists package
    discard <| Kukw.Config.pathExists (package.addExtension "olean")
  return none

-- kukw: implements PROJ_003.not_built, PROJ_003.lean_version, PROJ_003.other_reason
/--
Finds why the modules `todo` and the modules that they import cannot be read
from the search path, as they were last built: the first module that has no
build, whose build cannot be looked for, or whose header says that it was built
with another Lean than `kukw`, in the order of the imports. Modules in `seen`
are skipped. Returns `none` when it finds none of these.

The data of the modules that it reads is not freed: it runs only before `kukw`
exits with an error.
-/
partial def findUnreadable (todo : List Name) (seen : NameHashSet := {}) : IO (Option Unreadable) := do
  match todo with
  | [] => return none
  | mod :: rest =>
    if seen.contains mod then
      return ← findUnreadable rest seen
    let found ← try findOLean (← searchPathRef.get) mod
      catch e => return some (.inaccessible mod e)
    let some file := found
      | return some .notBuilt
    let bytes ← IO.FS.withFile file .read (·.read (USize.ofNat Kukw.OLeanHeader.size))
    match Kukw.OLeanHeader.read bytes with
    | .notOLean => return none
    | .otherFormat => return some (.otherLean none)
    | .olean build =>
      if build != Kukw.OLeanHeader.current then
        return some (.otherLean (some build))
    let (data, _) ← readModuleData file
    findUnreadable (data.imports.toList.map (·.module) ++ rest) (seen.insert mod)

-- kukw: implements PROJ_003.not_built, PROJ_003.lean_version, PROJ_003.other_reason, PROJ_001.every_command
/-- The message of `kukw command` for why the formal base in the directory `dir` cannot be read. -/
def Unreadable.message (command : String) (dir : System.FilePath) : Unreadable → String
  | .notBuilt =>
    s!"kukw {command}: the formal base in {dir}/ is not built\nRun `lake build` in {dir}/ first."
  | .otherLean build =>
    let current := Kukw.OLeanHeader.current
    let theirs := match build with
      | some build => Kukw.OLeanHeader.describe build current
      | none => "another Lean version, which kukw cannot read from the build"
    s!"kukw {command}: kukw was built with {Kukw.OLeanHeader.describe current (build.getD default)}, but the formal base in {dir}/ was built with {theirs}\nThe Lean versions of kukw and of the formal base must match."
  | .inaccessible mod error =>
    s!"kukw {command}: cannot read the module {mod} of the formal base in {dir}/: {error}"

-- kukw: implements PROJ_003.reads_last_build, PROJ_003.not_built, PROJ_003.lean_version, PROJ_003.other_reason
/--
Imports the modules `modules` of the formal base in the directory `dir`, as
they were last built, without building them. Run at the root of the project.
When they cannot be read, prints why on standard error, for the subcommand
`command`, and returns the exit code instead: that the formal base is not
built, that its build cannot be looked for, or that it was built with another
Lean than `kukw`, when `findUnreadable` finds so, and the error of Lean
otherwise.
-/
def importFormalBase (command : String) (dir : System.FilePath) (modules : Array Name) :
    IO (Except UInt32 Environment) := do
  match ← formalSearchPath dir with
  | .ok path => searchPathRef.set path
  | .error message =>
    IO.eprintln s!"kukw {command}: {message}"
    return .error 1
  try
    return .ok (← importModules (modules.map ({ module := · })) {})
  catch e =>
    if let some reason ← (try findUnreadable modules.toList catch _ => pure none) then
      IO.eprintln (reason.message command dir)
      return .error 1
    let names := ", ".intercalate (modules.map toString).toList
    let what := if modules.size == 1 then s!"the module {names}" else s!"the modules {names}"
    IO.eprintln s!"kukw {command}: cannot read {what}: {e}\nRun `lake build` in {dir}/ first."
    return .error 1

-- kukw: implements REQ_001.prints_id, REQ_001.undeclared_error, REQ_001.reads_requirements
/--
Prints the next ID of the requirement area `area`, read from the requirements
that the root module `Requirements` of the formal base imports, as they were
last built. Run at the root of the project. Returns the exit code.
-/
def nextId (area : String) : IO UInt32 := do
  let dir ← match ← findFormalBase "next-id" with
    | .ok settings => pure settings.formalBase.dir
    | .error code => return code
  let env ← match ← importFormalBase "next-id" dir #[`Requirements] with
    | .ok env => pure env
    | .error code => return code
  match Kukw.NextId.nextId env area with
  | .ok id =>
    IO.println id
    return 0
  | .error message =>
    IO.eprintln s!"kukw next-id: {message}"
    return 1

-- kukw: implements requirement_modules, spec_modules; follows RequirementIds.RequirementModules
/--
The root modules of the formal base in the directory `dir` that
`kukw check-links`, `kukw check-axioms` and `kukw show-requirements` read: `Requirements`, and `Specs`
when the directory has the file `Specs.lean`. A formal base without it has no
specs yet. When it cannot tell whether the file exists, prints why on standard
error, for the subcommand `command`, and returns the exit code instead, so that
the specs are never left out without a word.
-/
def rootModules (command : String) (dir : System.FilePath) : IO (Except UInt32 (Array Name)) := do
  let specs := dir / "Specs.lean"
  let hasSpecs ← try Kukw.Config.optionalFileExists specs
    catch e =>
      IO.eprintln s!"kukw {command}: cannot read {specs}: {Kukw.Config.withoutFile e}"
      return .error 1
  return .ok (if hasSpecs then #[`Requirements, `Specs] else #[`Requirements])

-- kukw: implements PROJ_002.no_match_warned, PROJ_002.ambiguous_line_comment, PROJ_002.unsearchable_directory
/--
Finds the files of the implementation and the tests that the setting `code` of
`settings` selects, below the working directory, the root of the project.
Prints a warning on standard error for each pattern without `!` that matches
no file, and for each pattern with `!` that excludes no file of its entry,
naming the entry by its position. When entries with different line comments
select a file, or the files cannot be searched, prints why on standard error,
for the subcommand `command`, and returns the exit code instead.
-/
def findCodeFiles (command : String) (settings : Kukw.Config.Settings) :
    IO (Except UInt32 Kukw.CodeFiles.Found) := do
  let result ← try
      Kukw.CodeFiles.find "." settings.code settings.formalBase.path
    catch e =>
      IO.eprintln s!"kukw {command}: cannot search the files that `code` in {Kukw.Config.file} names: {e}"
      return .error 1
  match result with
  | .ok found =>
    for unused in found.unmatched do
      let what := match unused.entry with
        | some n => s!"in entry {n} of `code` excludes no file that the entry matches"
        | none => "in `code` matches no file"
      IO.eprintln s!"kukw {command}: warning: {Kukw.Config.file}: the pattern {unused.text.quote} {what}"
    return .ok found
  | .error message =>
    IO.eprintln s!"kukw {command}: {Kukw.Config.file}: {message}"
    return .error 1

-- kukw: implements PROJ_002.unreadable_file
/--
Reads the text of the files `files` of the implementation and the tests, each
given as the components of its path relative to the working directory, the
root of the project, with its line comment. When a file cannot be read, or is
not valid UTF-8, prints which file and why on standard error, for the
subcommand `command`, and returns the exit code instead.
-/
def readCodeFiles (command : String) (files : Array (List String × String)) :
    IO (Except UInt32 (Array Kukw.TraceCommentCheck.CodeFile)) := do
  let mut read := #[]
  for (components, lineComment) in files do
    let path := "/".intercalate components
    let bytes ← try IO.FS.readBinFile path
      catch e =>
        IO.eprintln s!"kukw {command}: cannot read {path}: {Kukw.Config.withoutFile e}"
        return .error 1
    let some text := String.fromUTF8? bytes
      | IO.eprintln s!"kukw {command}: cannot read {path}: it is not valid UTF-8"
        return .error 1
    read := read.push { path, lineComment, text }
  return .ok read

-- kukw: implements TRACE_003.run_at_root, TRACE_003.exit_status, TRACE_005.exit_status
/--
Checks the links of the specs to the acceptance criteria, as the verification
level of each criterion requires, among the requirements and the specs that the
root modules `rootModules` of the formal base import, as they were last built, and checks against them the trace
link comments of the files of the implementation and the tests that `code` in
`kukw.config.toml` names. Run at the root of the project. It reads the files
after the formal base, so that a formal base that cannot be read is reported
alone, and before it prints the report. Returns the exit code.
-/
def checkLinks : IO UInt32 := do
  let settings ← match ← findFormalBase "check-links" with
    | .ok settings => pure settings
    | .error code => return code
  let dir := settings.formalBase.dir
  let found ← match ← findCodeFiles "check-links" settings with
    | .ok found => pure found
    | .error code => return code
  let modules ← match ← rootModules "check-links" dir with
    | .ok modules => pure modules
    | .error code => return code
  let env ← match ← importFormalBase "check-links" dir modules with
    | .ok env => pure env
    | .error code => return code
  let files ← match ← readCodeFiles "check-links" found.files with
    | .ok files => pure files
    | .error code => return code
  let result := Kukw.LinkCheck.check env (if settings.code.isEmpty then none else some files)
  IO.print result.report
  return if result.isOk then 0 else 1

-- kukw: implements CHECK_001.run_at_root, CHECK_001.exit_status
/--
Checks, with `Kukw.AxiomCheck.check`, the axioms of the declarations of the
formal base, among the requirements and the specs that the root modules
`rootModules` of the formal base import, as they were last built, and every
acceptance criterion to be proved that is declared there and that a spec links
to. Run at the root of the project. Returns the exit code.
-/
def checkAxioms : IO UInt32 := do
  let dir ← match ← findFormalBase "check-axioms" with
    | .ok settings => pure settings.formalBase.dir
    | .error code => return code
  let modules ← match ← rootModules "check-axioms" dir with
    | .ok modules => pure modules
    | .error code => return code
  let env ← match ← importFormalBase "check-axioms" dir modules with
    | .ok env => pure env
    | .error code => return code
  let result := Kukw.AxiomCheck.check env (Kukw.AxiomCheck.isInFormalBase env)
  IO.print result.report
  return if result.isOk then 0 else 1

-- kukw: implements VIEW_001.colors_on_terminal, VIEW_001.no_colors_elsewhere, VIEW_001.no_color_variable, VIEW_001.color_option, VIEW_001.no_color_option
/--
Whether the output of `kukw show-requirements` has colors: what `option` says,
the option `--color` or `--no-color` if one is given, and otherwise when standard
output is a terminal and `NO_COLOR` is not set to a non-empty value.
-/
def usesColor (option : Option Bool) : IO Bool := do
  if let some color := option then
    return color
  let noColor := (← IO.getEnv "NO_COLOR").any (!·.isEmpty)
  return (← (← IO.getStdout).isTty) && !noColor

-- kukw: implements VIEW_001.rejects_other_arguments, VIEW_001.undeclared_id, VIEW_001.run_at_root, VIEW_001.reads_comments, VIEW_001.exit_status
/--
Shows, with `Kukw.RequirementView`, the requirements of the formal base whose
IDs the arguments `args` give, or every requirement with `--all`, among the
requirements and the specs that the root modules `rootModules` of the formal
base import, as they were last built, with the trace link comments of the files
of the implementation and the tests that `code` in `kukw.config.toml` names.
Run at the root of the project. The output has colors as `usesColor` says. It
reads the files after the formal base and after it checks the IDs, so that a
formal base that cannot be read, or an ID that is not declared, is reported
alone. Returns the exit code.
-/
def showRequirements (args : List String) : IO UInt32 := do
  let some parsed := Kukw.RequirementView.Arguments.parse args
    | IO.eprintln usage
      return 1
  let settings ← match ← findFormalBase "show-requirements" with
    | .ok settings => pure settings
    | .error code => return code
  let dir := settings.formalBase.dir
  let found ← match ← findCodeFiles "show-requirements" settings with
    | .ok found => pure found
    | .error code => return code
  let modules ← match ← rootModules "show-requirements" dir with
    | .ok modules => pure modules
    | .error code => return code
  let env ← match ← importFormalBase "show-requirements" dir modules with
    | .ok env => pure env
    | .error code => return code
  let known := (declaredRequirements env).map (·.id) ++ (withdrawnRequirements env).map (·.id)
  let ids ← if parsed.all then
      pure (Kukw.RequirementView.selectAll known)
    else
      match Kukw.RequirementView.selectGiven (known.foldl NameSet.insert {}) parsed.ids with
      | .ok ids => pure ids
      | .error unknown =>
        for id in unknown do
          IO.eprintln s!"kukw show-requirements: {id} is neither a declared nor a withdrawn requirement"
        return 1
  let files ← match ← readCodeFiles "show-requirements" found.files with
    | .ok files => pure files
    | .error code => return code
  let comments := files.flatMap fun f => Kukw.TraceCommentCheck.read f.path f.lineComment f.text
  let entries ← Kukw.RequirementView.entries env ids comments
  let color ← usesColor parsed.color
  IO.print (Kukw.RequirementView.render color (!settings.code.isEmpty) entries)
  return 0

-- kukw: implements CHECK_001.no_arguments
/-- Runs the `kukw` command with the arguments `args`. Returns the exit code. -/
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"kukw {Kukw.version}"
    return 0
  | ["check-axioms"] =>
    checkAxioms
  | ["check-links"] =>
    checkLinks
  | ["next-id", area] =>
    nextId area
  | "show-requirements" :: args =>
    showRequirements args
  | _ =>
    IO.eprintln usage
    return 1

end Kukw.Cli
