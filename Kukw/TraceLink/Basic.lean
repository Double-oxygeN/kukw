module

public import Lean
public import Kukw.Requirement.Basic

/-!
# Trace links from specs: data

The structures of the trace links and the environment extension that records the
links declared with `formalizes`, from declarations of specs to the acceptance
criteria of requirements and to the terms of the glossary. The command is in
`Kukw.TraceLink`.

A term has no verification level, so the checks of the levels and the proofs read
only the links to criteria, with `traceLinks`.

The extensions and the functions that read them are not `meta`, so that a program
such as the `kukw` command can read them from an imported environment.
The functions read the entries of each module, so they also work in an
environment imported without loading the states of its extensions.
-/

public section

namespace Kukw

open Lean

-- kukw: follows SpecLinks.Linked
/-- What a link of a spec links to a criterion. -/
inductive Linked where
  /-- A theorem, linked with the proposition that it proves. -/
  | theorem
  /--
  A theorem whose proposition is about the initial states, the transitions or the
  invariants of a Veil model. `formalizes` records it as a theorem, and
  `kukw check-links` finds it.
  -/
  | modelTheorem
  -- kukw: follows SpecLinks.LinkedProperty
  /--
  An `invariant` or a `safety` property of a Veil model, linked inside its model,
  with the theorems of the verification conditions of the model that prove it: every
  verification condition that Veil generates, except the alternatives that it does
  not prove.
  -/
  | property (conditions : Array Name)
  -- kukw: follows SpecLinks.LinkedTemporalProperty
  /--
  A temporal property of a Veil model, linked inside its model with its formula,
  with its proof: the theorem that proves the property and the theorem that every
  state of the model has a next one, in `theorems`, because Veil states the first for
  the infinite runs of the model in which its invariants always hold, and the
  theorems of the verification conditions of the model, in `conditions`, as for a
  property.
  -/
  | temporal (theorems conditions : Array Name)
  -- kukw: end
  /-- Another declaration of a Veil model, linked inside that model, such as an action or a ghost relation. -/
  | modelDeclaration
  deriving Repr, BEq, Inhabited

-- kukw: follows SpecLinks.CriterionLink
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
  /-- What the declaration is, with what proves it. -/
  linked : Linked := .modelDeclaration
  /--
  The text of what the declaration formalizes, as the spec writes it: the
  proposition or the formula after `as`, the expression of a property of a Veil
  model, or the declaration of an action, a transition, a procedure, the
  initializer, an assumption or a trusted invariant of a Veil model. It is
  `none` for any other declaration, such as a ghost relation, whose text Veil
  does not keep.
  -/
  text : Option String := none
  /--
  The declarations that the claim names, as `statedNames` gives them: the
  proposition or the formula after `as`, or the expression of a property of a Veil
  model, with the actions and the components of the model that its text writes, and
  the fields and the constructors that `withPartsOfTypes` adds. It is empty for any other
  declaration, which states no claim.
  -/
  names : Array Name := #[]
  /--
  What the text of the claim writes itself, in the order in which it is first
  written, each once: declarations, also as a field, a constructor or a notation, and
  the actions and the components of the model of a property or a formula. Some of them
  may not be among `names`.
  -/
  written : Array Name := #[]
  deriving Repr, BEq, Inhabited

-- kukw: follows SpecLinks.TermLink
/-- A trace link to a term of the glossary from the declaration that represents what the term names in the specs. -/
structure TermLink where
  /-- The reference name of the term, such as `veil_property`. -/
  term : Name
  /--
  The declaration that represents what the term names. A component of the state or
  the theory of a Veil model has the name that `componentName?` gives.
  -/
  decl : Name
  /--
  The declaration as the spec writes it, without its doc comment, or `none` when it
  has no place in the source.
  -/
  text : Option String := none
  deriving Repr, BEq, Inhabited

-- kukw: follows SpecLinks.SpecLink
/-- What is written with `formalizes` in a spec: a link to a criterion or to a term. -/
inductive SpecLink where
  /-- A link to a criterion. -/
  | criterion (link : TraceLink)
  /-- A link to a term. -/
  | term (link : TermLink)
  deriving Repr, BEq, Inhabited

-- kukw: follows RequirementIds.linked
/-- The trace links declared with `formalizes`, collected across imported modules. -/
initialize specLinkExt : SimplePersistentEnvExtension SpecLink (Array SpecLink) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.specLinkExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

-- kukw: follows SpecLinks.linksToCriteria
/-- The trace links to criteria declared in `env`. -/
def traceLinks (env : Environment) : Array TraceLink :=
  (allEntries specLinkExt env).filterMap fun
    | .criterion link => some link
    | .term _ => none

-- kukw: follows SpecLinks.linksToTerms
/-- The trace links to terms declared in `env`. -/
def termLinks (env : Environment) : Array TermLink :=
  (allEntries specLinkExt env).filterMap fun
    | .term link => some link
    | .criterion _ => none

-- kukw: end

/-- The texts of the ghost relations, the ghost functions, the actions and the components of the Veil models of the module that is being elaborated, by their names, as `componentName?` gives that of a component. -/
initialize veilTextExt : EnvExtension (NameMap String) ←
  registerEnvExtension (pure {})

/-! ## The components of a Veil model -/

/--
When the declaration `decl` of `env` is the field that Veil makes of a component of
the state or the theory of a Veil model, such as `Warehouse.State.reserved_for`, the
name of the component as a user writes it, such as `Warehouse.reserved_for`. The names
of the two structures are Veil's, and are written here so that a program that reads
an environment does not import Veil; the tests check that they agree.
-/
def componentName? (env : Environment) (decl : Name) : Option Name :=
  match privateToUserName decl with
  | .str (.str model record) component =>
    if (record == "State" || record == "Theory") && env.contains (model ++ `State) && env.contains (model ++ `Theory) &&
        env.isProjectionFn decl then some (.str model component)
    else none
  | _ => none

/-- The field of the state or the theory of a Veil model of `env` whose component has the name `component`, as `componentName?` gives it. -/
def componentField? (env : Environment) (component : Name) : Option Name :=
  match component with
  | .str model name => [`State, `Theory].findSome? fun record =>
    let field := .str (model ++ record) name
    if (componentName? env field).isSome then some field else none
  | _ => none

/--
Whether the declaration `decl` of `env` is one that Veil makes for a model, and that no
spec writes: the structures of the state and the theory, and the class and the type of an
`enum`, each with what is declared below it. The endings of the names are Veil's, and are written here so
that a program that reads an environment does not import Veil; the tests check that
they agree.
-/
def isVeilInternal (env : Environment) (decl : Name) : Bool :=
  go (privateToUserName decl)
where
  /-- Whether `name`, or a name above it, is one that Veil makes. -/
  go : Name → Bool
    | .str model last =>
      (env.contains (model ++ `State) && env.contains (model ++ `Theory) &&
        (last == "State" || last == "Theory" || last.endsWith "_EnumClass" || last.endsWith "_IndT")) || go model
    | .num model _ => go model
    | .anonymous => false

/-- Whether the declaration `decl` of `env` is an action of a Veil model, or what initializes it. Veil defines the transition of each below its name; the tests check that it is found. -/
def isVeilAction (env : Environment) (decl : Name) : Bool :=
  env.contains (decl ++ `ext ++ `tr)

/--
The name of the conjunction of the properties and trusted invariants of a Veil
model, below the name of the model, as `#gen_spec` declares it. It is
`Veil.assembledInvariantsName`, which is written here so that a program that
reads an environment does not import Veil; the tests check that they agree.
-/
def veilInvariantsName : Name := `Invariants

/-- The name of the conjunction of the assumptions of a Veil model, likewise. It is `Veil.assembledAssumptionsName`. -/
def veilAssumptionsName : Name := `Assumptions

/-- The name of the theorem of `prove_progress_by`, below the name of the model. -/
def progressTheoremName : Name := `progress ++ `_proof

/-! ## What a claim names -/

/--
The type of which `name` is a field or a constructor, and `name` itself when it is
neither.
-/
def typeOfPart (env : Environment) (name : Name) : Name :=
  if let some type := env.getProjectionStructureName? name then type
  else match env.find? name with
    | some (.ctorInfo constructor) => constructor.induct
    | _ => name

/--
`names`, what a claim names, with the fields and the constructors among `written`, what its text writes,
whose type `names` has. Lean does not keep the field `number` of
`{ number := n }` in a proposition, only the constructor of the structure.
-/
def withPartsOfTypes (env : Environment) (names written : Array Name) : Array Name :=
  let types := names.foldl (fun types name => types.insert (typeOfPart env name)) ({} : NameSet)
  names ++ written.filter fun name =>
    let type := typeOfPart env name
    type != name && types.contains type && !names.contains name

/--
Adds to `names` the constants of `e`, a part of a property or a formula of a Veil
model whose local definitions are unfolded. Where `isOpened` holds for `casesOn`
of the theory or the state, Veil binds every component of it with its type, and
only the components that are used count.
-/
private partial def namesOfPart (isOpened : Name → Bool) (names : NameSet) (e : Expr) : NameSet :=
  match e with
  | .const name _ => names.insert name
  | .lam _ type body _ | .forallE _ type body _ => namesOfPart isOpened (namesOfPart isOpened names type) body
  | .letE _ type value body _ => [type, value, body].foldl (namesOfPart isOpened) names
  | .mdata _ e | .proj _ _ e => namesOfPart isOpened names e
  | .app .. =>
    let args := e.getAppArgs
    if e.getAppFn.constName?.any isOpened then components names args.back!
    else args.foldl (namesOfPart isOpened) (namesOfPart isOpened names e.getAppFn)
  | _ => names
where
  /-- `namesOfPart` for the last argument of such a `casesOn`, a function of the components. -/
  components (names : NameSet) : Expr → NameSet
    | .lam _ type body _ =>
      components (if body.hasLooseBVar 0 then namesOfPart isOpened names type else names) body
    | e => namesOfPart isOpened names e

/-- `e` with its local definitions unfolded, so that those that it does not use are gone. -/
private partial def unfoldLocal (e : Expr) : Expr :=
  e.replace fun
    | .letE _ _ value body _ => some (unfoldLocal (body.instantiate1 value))
    | _ => none

/--
The declarations that `claim` names: a proposition, or, with the name `model` of a
Veil model, the definition that Veil gives to a property or a formula of it.

Such a definition is not only what the source writes. Its parameters hold what the
guards of all actions need, and it defines the transition of every action, also
when the formula names none. It also puts the theory and the state together for
each ghost relation, from all components of the model. This is left out, and so are
the transitions of the actions that the formula names, because what an action does
is not a part of the claim.

The names below the name of the model are Veil's, and are written here so that this
module does not import Veil; the tests check that they agree.
-/
def statedNames (claim : Expr) (model? : Option Name := none) : Array Name :=
  match model? with
  | none => claim.getUsedConstants
  | some model =>
    let records := [model ++ `Theory, model ++ `State]
    let isBelow (last : Name) (name : Name) := records.any fun record => privateToUserName name == record ++ last
    let isPart (name : Name) := records.any (·.isPrefixOf (privateToUserName name))
    let isTransition (name : Name) := model.isPrefixOf (privateToUserName name) && name matches .str (.str _ "ext") "tr"
    let written := unfoldLocal <| (belowParameters claim).replace fun e =>
      if e.getAppFn.constName?.any (isBelow `mk) then some (.sort .zero) else none
    (namesOfPart (isBelow `casesOn) {} written).toArray.filter fun name => !isPart name && !isTransition name
where
  /-- The body of a definition, without its parameters. -/
  belowParameters : Expr → Expr
    | .lam _ _ body _ => belowParameters body
    | e => e

/--
When the declaration `decl` of `env` is a part of the conjunction `conjunction`, such
as `Invariants`, that `#gen_spec` declares for a Veil model, the model.
-/
private def conjunctModel? (env : Environment) (conjunction decl : Name) : Option Name := Id.run do
  let model := decl.getPrefix
  let some value := (env.find? (model ++ conjunction)).bind (·.value?)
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

/--
When the declaration `decl` of `env` is a property or a trusted invariant of a
Veil model, the model, found from the conjunction of the properties and
trusted invariants of the model, which `#gen_spec` declares and which does not
tell them apart. A property of a model whose `#gen_spec` has not run yet is not
found. `formalizes` recognizes the properties linked outside their model with
it, and `kukw check-links` the properties that a `kukw:` comment names.
-/
def veilPropertyModel? (env : Environment) (decl : Name) : Option Name :=
  conjunctModel? env veilInvariantsName decl

/-- When the declaration `decl` of `env` is an assumption of a Veil model, the model, found as `veilPropertyModel?` finds that of a property. -/
def veilAssumptionModel? (env : Environment) (decl : Name) : Option Name :=
  conjunctModel? env veilAssumptionsName decl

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
