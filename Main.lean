module

import Lean
import Kukw.Version
import Kukw.AxiomCheck
import Kukw.NextId
import Kukw.LinkCheck
import Kukw.OLeanHeader

open Lean

/-- The usage message of the `kukw` command. -/
def usage : String := "usage: kukw --version
       kukw check-axioms <module>...
       kukw check-links
       kukw next-id <area>"

/--
Checks, with `Kukw.AxiomCheck.check`, the axioms of the declarations of the
modules `modules` and of the modules below them that they import, and every
requirement to be proved that is declared in the imported modules and that a
spec links to. The modules must be built. Returns the exit code.
-/
def checkAxioms (modules : List Name) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map ({ module := · })) {}
  let result := Kukw.AxiomCheck.check env (Kukw.AxiomCheck.isInModules env modules)
  IO.print result.report
  return if result.isOk then 0 else 1

-- kukw: implements REQ_001
/-- The directory of the formal package, relative to the root of the project. -/
def formalDir : System.FilePath := "formal"

-- kukw: implements REQ_001
/-- Whether the working directory has a formal package in `formalDir`. -/
def hasFormalPackage : IO Bool := do
  return (← (formalDir / "lakefile.toml").pathExists) || (← (formalDir / "lakefile.lean").pathExists)

-- kukw: implements REQ_001
/--
The search path of the formal package in `formalDir`, as `lake env` gives it:
the build directories of the package and its dependencies, and the library of
its toolchain. It builds nothing.

`LEAN_PATH` is cleared for `lake`, so that a `kukw` run by `lake exe` in
another package does not pass on the search path of that package, to which
`lake env` would add its own. `ELAN_TOOLCHAIN` is cleared, so that elan picks
the toolchain of `formalDir` when `lake` is elan's proxy. Under `lake exe`, the
`lake` that runs is that of the toolchain of the other package, which comes
first in `PATH`; the toolchains of the two packages are expected to match.
-/
def formalSearchPath : IO (Except String System.SearchPath) := do
  let out ← try
      IO.Process.output {
        cmd := "lake", args := #["env"], cwd := formalDir,
        env := #[("LEAN_PATH", none), ("ELAN_TOOLCHAIN", none)] }
    catch e =>
      return .error s!"cannot run `lake env` in {formalDir}: {e}"
  if out.exitCode != 0 then
    return .error s!"`lake env` failed in {formalDir}:\n{out.stderr}"
  match (out.stdout.splitOn "\n").find? (·.startsWith "LEAN_PATH=") with
  | some line => return .ok (System.SearchPath.parse (line.drop "LEAN_PATH=".length).toString)
  | none => return .error s!"`lake env` in {formalDir} gave no LEAN_PATH"

-- kukw: implements REQ_001, TRACE_003
/-- Why the modules of the formal package cannot be read. -/
inductive Unreadable where
  /-- A module has no build. -/
  | notBuilt
  /-- A module was built with another Lean than `kukw`: with `build`, if its header says which. -/
  | otherLean (build : Option Kukw.OLeanHeader.LeanBuild)

-- kukw: implements REQ_001, TRACE_003
/--
Finds why the modules `todo` and the modules that they import cannot be read
from the search path, as they were last built: the first module that has no
build, or whose header says that it was built with another Lean than `kukw`, in
the order of the imports. Modules in `seen` are skipped. Returns `none` when it
finds neither.

The data of the modules that it reads is not freed: it runs only before `kukw`
exits with an error.
-/
partial def findUnreadable (todo : List Name) (seen : NameHashSet := {}) : IO (Option Unreadable) := do
  match todo with
  | [] => return none
  | mod :: rest =>
    if seen.contains mod then
      return ← findUnreadable rest seen
    let some file ← (← searchPathRef.get).findModuleWithExt "olean" mod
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

-- kukw: implements REQ_001, TRACE_003
/-- The message of `kukw command` for why the formal package in `formalDir` cannot be read. -/
def Unreadable.message (command : String) : Unreadable → String
  | .notBuilt =>
    s!"kukw {command}: the formal package in {formalDir}/ is not built\nRun `lake build` in {formalDir}/ first."
  | .otherLean build =>
    let current := Kukw.OLeanHeader.current
    let theirs := match build with
      | some build => Kukw.OLeanHeader.describe build current
      | none => "another Lean version, which kukw cannot read from the build"
    s!"kukw {command}: kukw was built with {Kukw.OLeanHeader.describe current (build.getD default)}, but the formal package in {formalDir}/ was built with {theirs}\nThe Lean versions of kukw and of the formal package must match."

-- kukw: implements REQ_001, TRACE_003
/--
Imports the modules `modules` of the formal package in `formalDir`, as they
were last built, without building them. Run at the root of the project. When
they cannot be read, prints why on standard error, for the subcommand
`command`, and returns the exit code instead: that the package is not built, or
that it was built with another Lean than `kukw`, when `findUnreadable` finds
so, and the error of Lean otherwise.
-/
def importFormalPackage (command : String) (modules : Array Name) : IO (Except UInt32 Environment) := do
  unless ← hasFormalPackage do
    IO.eprintln s!"kukw {command}: no formal package in {formalDir}/ of the working directory\nRun it at the root of the project."
    return .error 1
  match ← formalSearchPath with
  | .ok path => searchPathRef.set path
  | .error message =>
    IO.eprintln s!"kukw {command}: {message}"
    return .error 1
  try
    return .ok (← importModules (modules.map ({ module := · })) {})
  catch e =>
    if let some reason ← (try findUnreadable modules.toList catch _ => pure none) then
      IO.eprintln (reason.message command)
      return .error 1
    let names := ", ".intercalate (modules.map toString).toList
    let what := if modules.size == 1 then s!"the module {names}" else s!"the modules {names}"
    IO.eprintln s!"kukw {command}: cannot read {what}: {e}\nRun `lake build` in {formalDir}/ first."
    return .error 1

-- kukw: implements REQ_001
/--
Prints the next ID of the requirement area `area`, read from the requirements
that the root module `Requirements` of the formal package in `formalDir`
imports, as they were last built. Run at the root of the project. Returns the
exit code.
-/
def nextId (area : String) : IO UInt32 := do
  let env ← match ← importFormalPackage "next-id" #[`Requirements] with
    | .ok env => pure env
    | .error code => return code
  match Kukw.NextId.nextId env area with
  | .ok id =>
    IO.println id
    return 0
  | .error message =>
    IO.eprintln s!"kukw next-id: {message}"
    return 1

-- kukw: implements TRACE_003
/--
The root modules of the formal package in `formalDir` that `kukw check-links`
reads: `Requirements`, and `Specs` when the package has its file `Specs.lean`.
A package without it has no specs yet.
-/
def checkLinksModules : IO (Array Name) := do
  if ← (formalDir / "Specs.lean").pathExists then
    return #[`Requirements, `Specs]
  return #[`Requirements]

-- kukw: implements TRACE_003
/--
Reports every acceptance criterion marked `formalized` that no spec links to,
among the requirements and the specs that the root modules `checkLinksModules`
of the formal package in `formalDir` import, as they were last built. Run at
the root of the project. Returns the exit code.
-/
def checkLinks : IO UInt32 := do
  let env ← match ← importFormalPackage "check-links" (← checkLinksModules) with
    | .ok env => pure env
    | .error code => return code
  let result := Kukw.LinkCheck.check env
  IO.print result.report
  return if result.isOk then 0 else 1

-- kukw: implements REQ_001, TRACE_003
/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"kukw {Kukw.version}"
    return 0
  | "check-axioms" :: modules@(_ :: _) =>
    checkAxioms (modules.map String.toName)
  | ["check-links"] =>
    checkLinks
  | ["next-id", area] =>
    nextId area
  | _ =>
    IO.eprintln usage
    return 1
