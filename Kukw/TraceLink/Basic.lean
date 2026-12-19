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

-- kukw: implements TRACE_001, TRACE_002, TRACE_003, VIEW_001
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
  /--
  Whether the declaration is a declaration of the Veil model that is being
  elaborated where it is linked, such as a property, an action or a ghost
  relation of the model: a declaration of a Veil model linked inside its model.
  -/
  inModel : Bool := false
  /--
  The text of what the declaration formalizes, as the spec writes it: the
  proposition after `as` of a theorem, the expression of a property of a Veil
  model linked inside its model, or the declaration of an action, a transition,
  a procedure, the initializer, an assumption or a trusted invariant of a Veil
  model linked inside its model. It is `none` for any other declaration, such
  as a ghost relation, whose text Veil does not keep.
  -/
  text : Option String := none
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

/--
The name of the conjunction of the properties and trusted invariants of a Veil
model, below the name of the model, as `#gen_spec` declares it. It is
`Veil.assembledInvariantsName`, which is written here so that a program that
reads an environment does not import Veil; the tests check that they agree.
-/
def veilInvariantsName : Name := `Invariants

-- kukw: implements TRACE_003, TRACE_005
/--
When the declaration `decl` of `env` is a property or a trusted invariant of a
Veil model, the model, found from the conjunction of the properties and
trusted invariants of the model, which `#gen_spec` declares and which does not
tell them apart. A property of a model whose `#gen_spec` has not run yet is not
found. `formalizes` recognizes the properties linked outside their model with
it, and `kukw check-links` the properties that a `kukw:` comment names.
-/
def veilPropertyModel? (env : Environment) (decl : Name) : Option Name := Id.run do
  let model := decl.getPrefix
  let some value := (env.find? (model ++ veilInvariantsName)).bind (·.value?)
    | return none
  -- The body is a conjunction of applications of the properties, under the
  -- parameters of the model. The definition also uses the state and the
  -- theory of the model, which are not properties.
  let mut body := value
  while body.isLambda do
    body := body.bindingBody!
  let mut pending := [body]
  while true do
    let e :: rest := pending | break
    match e.and? with
    | some (p, q) => pending := p :: q :: rest
    | none =>
      if e.getAppFn.constName? == some decl then return some model
      pending := rest
  return none

end Kukw

end
