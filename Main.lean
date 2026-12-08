module

import Lean
import Kukw.Version
import Kukw.AxiomCheck

open Lean

/-- The usage message of the `kukw` command. -/
def usage : String := "usage: kukw --version
       kukw check-axioms <module>..."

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

/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println s!"kukw {Kukw.version}"
    return 0
  | "check-axioms" :: modules@(_ :: _) =>
    checkAxioms (modules.map String.toName)
  | _ =>
    IO.eprintln usage
    return 1
