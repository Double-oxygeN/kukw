module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Trace links from specs: data

The structure of a trace link and the environment extension that records the
links declared with `formalizes`. The command is in `Kukw.TraceLink`.

The extension and the function that reads it are not `meta`, so that a program
such as the `kukw` command can read them from an imported environment.
The function reads the entries of each module, so it also works in an
environment imported without loading the states of its extensions.
-/

public section

namespace Kukw

open Lean

/-- A trace link from a declaration of a spec to the requirement that it formalizes. -/
structure TraceLink where
  /-- The ID of the requirement, such as `CORE_001`. -/
  requirementId : Name
  /-- The declaration that formalizes the requirement, such as a property of a Veil model. -/
  decl : Name
  deriving Repr, BEq, Inhabited

/-- The trace links declared with `formalizes`, collected across imported modules. -/
initialize traceLinkExt : SimplePersistentEnvExtension TraceLink (Array TraceLink) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.traceLinkExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- The trace links declared in `env`. -/
def traceLinks (env : Environment) : Array TraceLink :=
  allEntries traceLinkExt env

end Kukw

end
