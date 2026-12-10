module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Trace links from specs: data

The structure of a trace link and the environment extension that records the
links declared with `formalizes`, from declarations of specs to the acceptance
criteria of requirements. The command is in `Kukw.TraceLink`.

The extension and the function that reads it are not `meta`, so that a program
such as the `kukw` command can read them from an imported environment.
The function reads the entries of each module, so it also works in an
environment imported without loading the states of its extensions.
-/

public section

namespace Kukw

open Lean

-- kukw: implements TRACE_001, TRACE_002
/--
A trace link from a declaration of a spec to the acceptance criterion that it
formalizes.
-/
structure TraceLink where
  /-- The ID of the requirement, such as `CORE_001`. -/
  requirementId : Name
  /-- The full name of the criterion, such as `CORE_001.prints_version`. -/
  criterion : Name
  /-- The declaration that formalizes the criterion, such as a property of a Veil model or a theorem. -/
  decl : Name
  /--
  Whether the link states the proposition that the declaration, a theorem,
  proves, with `as`.
  -/
  hasProposition : Bool := false
  /--
  When the declaration is a property of a Veil model, the theorems of the
  verification conditions of the model that prove it: every verification
  condition that Veil generates, except the alternatives that it does not prove.
  -/
  modelProof : Option (Array Name) := none
  /--
  When the declaration is a property or a trusted invariant of a Veil model,
  linked outside the model, the model. Such a link has no verification
  conditions.
  -/
  outsideModel : Option Name := none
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
