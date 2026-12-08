module

public import Lean
public import Kukw.Requirement

/-!
# Trace links from specs

A spec links the declarations that formalize a requirement, such as the
properties of a Veil model, to the requirement with `formalizes`:

```lean
safety [single_leader] leader N ∧ leader M → N = M
formalizes CORE_001 with single_leader
```

Lean resolves the requirement and the declarations when the spec is built, so a
link to a requirement or a declaration that does not exist is an error. A
`module` file that uses the command imports this module with `public import`.
-/

public section

namespace Kukw

open Lean Elab Command

/-- A trace link from a declaration of a spec to the requirement that it formalizes. -/
structure TraceLink where
  /-- The ID of the requirement, such as `CORE_001`. -/
  requirementId : Name
  /-- The declaration that formalizes the requirement, such as a property of a Veil model. -/
  decl : Name
  deriving Repr, BEq, Inhabited

/-- The trace links declared with `formalizes`, collected across imported modules. -/
meta initialize traceLinkExt : SimplePersistentEnvExtension TraceLink (Array TraceLink) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.traceLinkExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- The trace links declared in `env`. -/
meta def traceLinks (env : Environment) : Array TraceLink :=
  traceLinkExt.getState env

/--
Links declarations of a spec, such as the properties of a Veil model, to the
requirement that they formalize. The requirement must be declared with
`requirement`, and every declaration must exist.

```lean
formalizes CORE_001 with single_leader, unique_ids
```
-/
syntax (name := formalizesCmd) "formalizes " ident " with " ident,+ : command

@[command_elab formalizesCmd, inherit_doc formalizesCmd]
meta def elabFormalizes : CommandElab := fun stx => do
  let `(formalizes $req:ident with $decls,*) := stx
    | throwUnsupportedSyntax
  let requirementId ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo req
  unless (requirementIds (← getEnv)).contains requirementId do
    throwErrorAt req "'{requirementId}' is not a requirement: declare it with `requirement`"
  for declStx in decls.getElems do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
    modifyEnv (traceLinkExt.addEntry · { requirementId, decl })

end Kukw

end
