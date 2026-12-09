module

import Lean
import Kukw.Version
import Kukw.AxiomCheck
import Kukw.NextId

open Lean

/-- The usage message of the `kukw` command. -/
def usage : String := "usage: kukw --version
       kukw check-axioms <module>...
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
/--
Prints the next ID of the requirement area `area`, read from the requirements
that the root module `Requirements` of the formal package imports, as they were
last built. Run in the formal package. Returns the exit code.
-/
def nextId (area : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← try
      importModules #[{ module := `Requirements }] {}
    catch e =>
      IO.eprintln s!"kukw next-id: cannot read the module Requirements: {e}\nRun it in the formal package after `lake build`."
      return 1
  match Kukw.NextId.nextId env area with
  | .ok id =>
    IO.println id
    return 0
  | .error message =>
    IO.eprintln s!"kukw next-id: {message}"
    return 1

-- kukw: implements REQ_001
/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"kukw {Kukw.version}"
    return 0
  | "check-axioms" :: modules@(_ :: _) =>
    checkAxioms (modules.map String.toName)
  | ["next-id", area] =>
    nextId area
  | _ =>
    IO.eprintln usage
    return 1
