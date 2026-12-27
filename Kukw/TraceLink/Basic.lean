module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Trace links from specs: data

The structures of the trace links and the environment extensions that record the
links declared with `formalizes`, from declarations of specs to the acceptance
criteria of requirements and to the terms of the glossary. The command is in
`Kukw.TraceLink`.

The links to criteria and those to terms are recorded apart, because a term has
no verification level: the checks of the levels and the proofs read only the
links to criteria.

The extensions and the functions that read them are not `meta`, so that a program
such as the `kukw` command can read them from an imported environment.
The functions read the entries of each module, so they also work in an
environment imported without loading the states of its extensions.
-/

public section

namespace Kukw

open Lean

-- kukw: implements spec_link; follows SpecLinks.SpecLink
/--
A trace link from a declaration of a spec to the acceptance criterion that it
formalizes: a theorem, linked with the proposition that it proves, or a
declaration of a Veil model, linked inside that model.
-/
structure TraceLink where
  /-- The ID of the requirement, such as `CORE_001`. -/
  requirementId : Name
  /-- The full name of the criterion, such as `CORE_001.prints_version`. -/
  criterion : Name
  /-- The declaration that formalizes the criterion, such as a property of a Veil model or a theorem. -/
  decl : Name
  /--
  Whether the link states, with `as`, what the declaration proves: the
  proposition of a theorem, or the formula of a temporal property of a Veil model.
  -/
  hasProposition : Bool := false
  -- kukw: implements linked_property; follows SpecLinks.LinkedProperty
  /--
  When the declaration is a property of a Veil model, the theorems of the
  verification conditions of the model that prove it: every verification
  condition that Veil generates, except the alternatives that it does not prove.
  -/
  modelProof : Option (Array Name) := none
  -- kukw: implements linked_temporal_property; follows SpecLinks.LinkedTemporalProperty
  /--
  When the link states the formula of a temporal property of a Veil model, the
  theorem that proves the property and the theorem that every state of the model
  has a next one, which are its proof together with `modelProof`: Veil states the
  first for the infinite runs of the model in which its invariants always hold.
  -/
  temporalProof : Option (Array Name) := none
  /--
  The text of what the declaration formalizes, as the spec writes it: the
  proposition or the formula after `as`, the expression of a property of a Veil
  model, or the declaration of an action, a transition, a procedure, the
  initializer, an assumption or a trusted invariant of a Veil model. It is
  `none` for any other declaration, such as a ghost relation, whose text Veil
  does not keep.
  -/
  text : Option String := none
  deriving Repr, BEq, Inhabited

-- kukw: implements spec_link; follows SpecLinks.SpecLink
/-- A trace link to a term of the glossary from the type that represents what the term names in the specs. -/
structure TermLink where
  /-- The reference name of the term, such as `veil_property`. -/
  term : Name
  /-- The type that represents what the term names. -/
  decl : Name
  /--
  The declaration of the type as the spec writes it, without its doc comment, or
  `none` when it has no place in the source.
  -/
  text : Option String := none
  deriving Repr, BEq, Inhabited

/-- The trace links to criteria declared with `formalizes`, collected across imported modules. -/
initialize traceLinkExt : SimplePersistentEnvExtension TraceLink (Array TraceLink) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.traceLinkExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- The trace links to criteria declared in `env`. -/
def traceLinks (env : Environment) : Array TraceLink :=
  allEntries traceLinkExt env

/-- The trace links to terms declared with `formalizes`, collected across imported modules. -/
initialize termLinkExt : SimplePersistentEnvExtension TermLink (Array TermLink) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.termLinkExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

/-- The trace links to terms declared in `env`. -/
def termLinks (env : Environment) : Array TermLink :=
  allEntries termLinkExt env

/-- The texts of the declarations with `ghost function` of the module that is being elaborated, by their full names. -/
initialize ghostFunctionTextExt : EnvExtension (NameMap String) ←
  registerEnvExtension (pure {})

/--
The name of the conjunction of the properties and trusted invariants of a Veil
model, below the name of the model, as `#gen_spec` declares it. It is
`Veil.assembledInvariantsName`, which is written here so that a program that
reads an environment does not import Veil; the tests check that they agree.
-/
def veilInvariantsName : Name := `Invariants

/-- The name of the theorem of `prove_progress_by`, below the name of the model. -/
def progressTheoremName : Name := `progress ++ `_proof

-- kukw: implements veil_property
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

-- kukw: implements temporal_property
/--
When the declaration `decl` of `env` is a temporal property of a Veil model that
can be proved, the model. Veil defines such a property as a predicate on the runs
of the model, a `Lentil.pred`, whose name is written here so that a program that
reads an environment does not import Veil; the tests check that it is found.
-/
def veilTemporalModel? (env : Environment) (decl : Name) : Option Name := Id.run do
  let model := decl.getPrefix
  unless env.contains (model ++ veilInvariantsName) do return none
  let some info := env.find? decl | return none
  unless info.isDefinition || info matches .axiomInfo _ do return none
  let mut type := info.type
  while type.isForall do
    type := type.bindingBody!
  return if type.isAppOf `Lentil.pred then some model else none

end Kukw

end
