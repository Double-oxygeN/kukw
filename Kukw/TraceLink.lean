module

public import Lean
public import Kukw.Requirement
public import Kukw.TraceLink.Basic
public meta import Kukw.Requirement.Basic
public meta import Kukw.TraceLink.Basic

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
The links are read with `traceLinks` of `Kukw.TraceLink.Basic`.
-/

public section

namespace Kukw

open Lean Elab Command

/--
Links declarations of a spec, such as the properties of a Veil model, to the
requirement that they formalize. The requirement must be declared with
`requirement`, and every declaration must exist.

```lean
formalizes CORE_001 with single_leader, unique_ids
```
-/
syntax (name := formalizesCmd) "formalizes " ident " with " ident,+ : command

-- kukw: implements REQ_002
@[command_elab formalizesCmd, inherit_doc formalizesCmd]
meta def elabFormalizes : CommandElab := fun stx => do
  let `(formalizes $req:ident with $decls,*) := stx
    | throwUnsupportedSyntax
  let requirementId ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo req
  if (withdrawnRequirementIds (← getEnv)).contains requirementId then
    throwErrorAt req "requirement '{requirementId}' is withdrawn: a spec does not link to it"
  unless (requirementIds (← getEnv)).contains requirementId do
    throwErrorAt req "'{requirementId}' is not a requirement: declare it with `requirement`"
  for declStx in decls.getElems do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
    modifyEnv (traceLinkExt.addEntry · { requirementId, decl })

end Kukw

end
