module

public import Lean
public import Kukw.Requirement
public import Kukw.TraceLink.Basic
public meta import Kukw.Requirement.Basic
public meta import Kukw.TraceLink.Basic
public meta import Veil

/-!
# Trace links from specs

A spec links the declarations that formalize an acceptance criterion of a
requirement to the criterion with `formalizes`. Inside a Veil model, a link
names the properties of the model:

```lean
safety [single_leader] leader N ∧ leader M → N = M
#gen_spec
#gen_theorems
formalizes CORE_001.one_leader with single_leader
```

To a criterion to be proved, a link names a temporal property of the model, and
states with `as` the formula of Veil's linear temporal logic that formalizes the
criterion:

```lean
temporal (only := verify) [elected_once] □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝))
prove_temporal_by [elected_once] …
prove_progress_by …
formalizes CORE_001.elected_once
  as □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝)) with elected_once
```

Kukw gives the formula no meaning of its own: Veil reads it, as it reads the one
of `temporal`, and the two definitions are compared. The proof is the theorem of
`prove_temporal_by`, whose statement is Veil's. Veil states it for the infinite
runs of the model in which its invariants always hold. So the proof also needs
every theorem that `#gen_theorems` adds for the verification conditions of the
model, which prove the invariants, and the theorem of `prove_progress_by`, that
every state has a next one, without which a state that is reached but belongs to
no infinite run is left out. The link records them, so that `kukw check-axioms`
checks them.

A link to a theorem proved by hand states, with `as`, the proposition that the
theorem proves, and Lean checks it, unfolding only reducible definitions, such
as `>` for `<`, so that the proposition says what the theorem says:

```lean
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
```

A criterion states a claim, so nothing else is linked to it. The declarations
that carry the meaning of a term of the glossary, such as the definitions that
these claims use, are linked to the term, by its reference name:

```lean
formalizes next_number with next
```

One identifier after `formalizes` is always a term, and a criterion is written
`<ID>.<name>`.

Lean resolves the criterion or the term, the declarations and the proposition
when the spec is built, so a link to one that does not exist, or to a theorem
that does not prove the proposition, is an error. A `module` file that uses the
command imports this module with `public import`. The links are read with
`traceLinks` and `termLinks` of `Kukw.TraceLink.Basic`.
-/

public section

namespace Kukw

open Lean Elab Command

/--
Links declarations of a spec to the acceptance criterion `<ID>.<name>` of a
requirement that they formalize: the properties of a Veil model, inside the
model, or, with `as` and the proposition that it proves, a theorem. A criterion
to be proved is linked to a temporal property of the model, with `as` and its
formula, after its proof with `prove_temporal_by`, that of the model with
`prove_progress_by`, and `#gen_theorems`. Other
declarations of a Veil model, such as its actions, may also be linked inside
the model, as far as the verification level of the criterion allows;
`kukw check-links` checks it.

With the reference name of a term of the glossary, links to the term the
declarations that carry its meaning, such as definitions, but no theorem, and no
property or trusted invariant of a Veil model.

```lean
formalizes CORE_001.one_leader with single_leader, unique_ids
formalizes CORE_001.elected_once as □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝)) with elected_once
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
formalizes next_number with next
```
-/
syntax (name := formalizesCmd) (priority := high) "formalizes " ident (&" as " term)? " with " ident,+ : command

@[inherit_doc formalizesCmd]
syntax (name := formalizesFormulaCmd) "formalizes " ident &" as " tlfml " with " ident,+ : command

/--
Proves, inside a Veil model after `#gen_spec`, that every state has a next one:
for every theory `th` that satisfies the assumptions of the model and every state
`st` that satisfies its invariants, there is a state `st'` with
`NextStep th st st'`. The hypotheses are `hass` and `hinv`. The theorem is
`progress._proof`, below the name of the model.

A formula of Veil's temporal logic speaks of infinite runs only, so a link of a
temporal property to a criterion to be proved needs this proof: with it, every
state that the model reaches is in such a run. A model that ends needs an action
that does nothing.
-/
syntax (name := proveProgressBy) "prove_progress_by" ppSpace tacticSeq : command

-- kukw: implements TRACE_002; follows RequirementProofs.proved
/--
The theorems of the verification conditions of the Veil model `mod`, which is
being elaborated: every verification condition that Veil generates, except the
alternatives that it does not prove. They exist once `#gen_theorems` has run.
-/
meta def veilConditionTheorems (mod : Veil.Module) : CommandElabM (Array Name) := do
  let some mgr ← (some <$> Veil.Verifier.readVCManager) <|> pure none
    | return #[]
  return (mgr.vcIdsInDependencyOrder fun _ => true).filterMap fun vcId => do
    let vc ← mgr.nodes[vcId]?
    let .induction metadata := vc.metadata | none
    if metadata.kind matches .alternative then none else some (mod.name ++ vc.name)

/--
When `decl` is an `invariant` or a `safety` property of the Veil model that is
being elaborated, the theorems of the verification conditions of the model.
-/
meta def veilModelProof? (decl : Name) : CommandElabM (Option (Array Name)) := do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | return none
  let isProperty := mod.assertions.any fun assertion =>
    (assertion.kind matches .invariant | .safety) && mod.name ++ assertion.name == decl
  if isProperty then some <$> veilConditionTheorems mod else return none

/-- When `decl` is a temporal property of the Veil model that is being elaborated, the model and the property. -/
meta def veilTemporalProperty? (decl : Name) :
    CommandElabM (Option (Veil.Module × Veil.TemporalProperty)) := do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | return none
  return (mod.temporalProperties.find? (mod.name ++ ·.name == decl)).map (mod, ·)

-- kukw: implements VIEW_001
/--
The text of the syntax `stx` as the source being elaborated writes it, from its
first token to its last, without the whitespace and the comments around it.
-/
meta def writtenText (stx : Syntax) : CommandElabM (Option String) := do
  let (some start, some stop) := (stx.getPos?, stx.getTailPos?)
    | return none
  return some (String.Pos.Raw.extract (← getFileMap).source start stop)

-- kukw: implements VIEW_001
/--
The text of the declaration `stx` as the source being elaborated writes it, as
`writtenText` gives it, with the lines after the first without the indentation
of the column at which the declaration starts, so that its lines keep their
layout relative to each other.
-/
meta def writtenDeclaration (stx : Syntax) : CommandElabM (Option String) := do
  let some text ← writtenText stx | return none
  let some start := stx.getPos? | return some text
  let column := ((← getFileMap).toPosition start).column
  let dedent (line : String) : String :=
    (line.drop (min column (line.toList.takeWhile (· == ' ')).length)).toString
  return some <| match text.splitOn "\n" with
    | first :: rest => "\n".intercalate (first :: rest.map dedent)
    | [] => text

-- kukw: implements VIEW_001
/--
When `decl` is a property or an invariant of the Veil model that is being
elaborated, its expression, as the model writes it.
-/
meta def veilPropertyText? (decl : Name) : CommandElabM (Option String) := do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | return none
  let some assertion := mod.assertions.find? fun assertion =>
      (assertion.kind matches .invariant | .safety) && mod.name ++ assertion.name == decl
    | return none
  writtenText assertion.term

-- kukw: implements TRACE_001
/--
Whether `decl` is a declaration of the Veil model that is being elaborated, as
Veil records the declarations of the model, such as a property, an action, a
ghost relation or a definition that Veil derives from them. The theorems that
`#gen_theorems` adds are not declarations of the model.
-/
meta def isVeilModelDeclaration (decl : Name) : CommandElabM Bool := do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | return false
  -- Veil records the declarations by their names below the model, which may
  -- have several components, such as `set_flag.ext`.
  return mod.name.isPrefixOf decl && decl != mod.name &&
    mod._declarations.contains (decl.replacePrefix mod.name .anonymous)

-- kukw: implements VIEW_001
/--
When `decl` is an action, a transition, a procedure, the initializer, an
assumption or a trusted invariant of the Veil model that is being elaborated,
its declaration, as the model writes it. Veil keeps the syntax of these, but
not of a ghost relation or of the definitions that it derives.
-/
meta def veilDeclarationText? (decl : Name) : CommandElabM (Option String) := do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | return none
  if let some p := mod.procedures.find? (mod.name ++ ·.name == decl) then
    return ← writtenDeclaration p.userSyntax
  if let some a := mod.assertions.find? fun a =>
      (a.kind matches .assumption | .trustedInvariant) && mod.name ++ a.name == decl then
    return ← writtenDeclaration a.userSyntax
  return none

-- kukw: implements TRACE_006
/--
Whether `decl` is a property, a temporal property or a trusted invariant of a
Veil model: of the one that is being elaborated, or of another one, as
`veilPropertyModel?` and `veilTemporalModel?` find it.
-/
meta def isVeilClaim (decl : Name) : CommandElabM Bool := do
  if let some mod := (Veil.localEnv.getState (← getEnv)).currentModule then
    if mod.assertions.any fun a =>
        (a.kind matches .invariant | .safety | .trustedInvariant) && mod.name ++ a.name == decl then
      return true
    if mod.temporalProperties.any (mod.name ++ ·.name == decl) then
      return true
  let env ← getEnv
  return (veilPropertyModel? env decl).isSome || (veilTemporalModel? env decl).isSome

-- kukw: implements TRACE_001, TRACE_006
/--
Whether the declaration `decl` was declared as a theorem. While elaborating, a
theorem of an imported module whose proof is not exported is seen as an axiom,
and so is a definition whose value is not exported, so the kind that Lean
records for the original declaration tells them apart.
-/
meta def isTheorem (decl : Name) : CommandElabM Bool :=
  return wasOriginallyTheorem (← getEnv) decl

-- kukw: implements TRACE_006, VIEW_001
/--
Links the declarations `declStxs` to the term whose reference name is written
at `termStx`. `proposition?` is the proposition after `as`, which such a link
does not have.
-/
meta def elabTermLink (termStx : Ident) (proposition? : Option Syntax) (declStxs : Array Ident) :
    CommandElabM Unit := do
  let term := termStx.getId
  resolveTerm termStx term "; an acceptance criterion is written `<ID>.<name>`"
  if let some proposition := proposition? then
    throwErrorAt proposition "a link to a term has no `as`: a term states no proposition, so write `formalizes {term} with <declaration>`"
  for declStx in declStxs do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
    let what ← if ← isTheorem decl then pure (some "a theorem")
      else if ← isVeilClaim decl then pure (some "a property or a trusted invariant of a Veil model")
      else pure none
    if let some what := what then
      throwErrorAt declStx "'{privateToUserName decl}' is {what}, which states a claim: link it to an acceptance criterion, and to the term '{term}' what carries its meaning, such as a definition"
    modifyEnv (termLinkExt.addEntry · { term, decl, text := ← veilDeclarationText? decl })

/-! ## The proof of a temporal property -/

/-- The name of the theorem of `prove_progress_by`, below the name of the model. -/
meta def progressTheoremName : Name := `progress ++ `_proof

/--
The binders and the conclusion of the statement that every state of the Veil
model `mod` has a next one. It is written with the definitions of Veil only: the
assumptions, the invariants and the transitions of the model.
-/
meta def progressStatement (mod : Veil.Module) :
    CommandElabM (Array (TSyntax ``Parser.Term.bracketedBinder) × Term) := do
  mod.throwIfSpecNotFinalized
  let parts := #[Veil.assembledAssumptionsName, Veil.assembledInvariantsName, Veil.assembledNextStepName]
  let (params, extraParams) ← mod.mkDerivedDefinitionsParamsMapFn (·.binder)
    (.derivedDefinition .actionLike (.ofArray parts))
  let apply (part : Name) (args : Array Ident) : CommandElabM Term := do
    let some definition := mod._derivedDefinitions[part]?
      | throwError "the Veil model {mod.name} has no {part}"
    let ((_, modelArgs), _) ← mod.declarationSplitBindersArgs part definition.declarationKind
    `(@$(mkIdent part) $modelArgs* $args*)
  let (th, st, st') := (mkIdent `th, mkIdent `st, mkIdent `st')
  let binders := params ++ extraParams ++ #[
    ← `(Parser.Term.bracketedBinderF| ($th : $Veil.environmentTheory)),
    ← `(Parser.Term.bracketedBinderF| ($st : $Veil.environmentState)),
    ← `(Parser.Term.bracketedBinderF| ($(mkIdent `hass) : $(← apply Veil.assembledAssumptionsName #[th]))),
    ← `(Parser.Term.bracketedBinderF| ($(mkIdent `hinv) : $(← apply Veil.assembledInvariantsName #[th, st])))]
  return (binders, ← `(∃ $st':ident, $(← apply Veil.assembledNextStepName #[th, st, st'])))

/--
Fails unless the current namespace is that of the Veil model `mod`. Veil finds
the definitions of a model by their short names, so a namespace opened inside the
model could have others of the same names.
-/
meta def requireModelNamespace (mod : Veil.Module) (ref : Syntax) (what : String) : CommandElabM Unit := do
  unless (← getCurrNamespace) == mod.name do
    throwErrorAt ref "{what} is written directly in the Veil model {mod.name}, not in a namespace opened inside it"

-- kukw: implements TRACE_001
@[command_elab proveProgressBy, inherit_doc proveProgressBy]
meta def elabProveProgressBy : CommandElab := fun stx => do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | throwError "`prove_progress_by` is written inside a Veil model"
  requireModelNamespace mod stx[0] "`prove_progress_by`"
  let mod ← mod.ensureVerificationSpec stx
  let (binders, conclusion) ← progressStatement mod
  let tactics : TSyntax ``Parser.Tactic.tacticSeq := ⟨stx[1]⟩
  elabCommand (← `(command|
    theorem $(mkIdent progressTheoremName) $binders* : $conclusion := by $tactics))

/-- Runs `x`, and fails without a further message when it logged an error. -/
meta def abortOnError (x : CommandElabM α) : CommandElabM α := do
  let before := (← get).messages
  modify ({ · with messages := {} })
  try
    let result ← x
    if (← get).messages.hasErrors then throwAbortCommand
    return result
  finally
    modify fun s => { s with messages := before ++ s.messages }

/--
The first components of the names that Veil writes as plain identifiers into the
definitions and the statements of a model: of its own constants and Lean's, such
as `Veil`, `VeilM` of `VeilM.assume`, `And` and `Option` of `Option.some`, and of
what it assembles for the model. Lean reads such a name as a variable, if there is
one that is called so, and as a declaration of the model, if there is one of the
whole name. `id`, which Veil writes only into a `transition`, is not among them.
-/
meta def capturedNames : List Name :=
  [`Veil, `VeilM, `MonadNonDet, `Loom, `Lentil, `Lasso, `Lean, `Std, `Classical,
    `And, `Not, `True, `False, `Array, `BEq, `Bool, `Decidable, `DecidableEq, `Fin, `Function, `Hashable,
    `Inhabited, `Int, `List, `Option, `Ord, `PUnit, `Repr, `Unit, `modify, `IsSubReaderOf,
    `IsSubStateOf, `wp,
    -- What Veil assembles for the model.
    `State, `Theory, `Label, `Assumptions, veilInvariantsName, `Safeties, `Init, `NextAct, `Next, `NextTr,
    `NextStep, `relationalTransitionSystem, `FieldConcreteType, `FieldAbstractType]

/-- The procedures of the Veil model `mod` that are declared with `transition`. -/
meta def transitionsOf (mod : Veil.Module) : Array Veil.ProcedureSpecification :=
  mod.procedures.filter (·.userSyntax.isOfKind ``Veil.transitionDefinition)

/--
One of `capturedNames` that `letI`, `let` or `have` gives to a variable in the
actions, the procedures, the assertions or the temporal properties of the Veil
model `mod`. Lean puts the value of a variable of `letI` in its place, so that no
bound variable is left of it. Veil keeps no syntax of a ghost relation or a ghost
function, so one there is not found.
-/
meta def capturingLet? (mod : Veil.Module) : Option Name :=
  let declarations := mod.procedures.map (·.userSyntax) ++ mod.assertions.map (·.userSyntax) ++
    mod.temporalProperties.map (·.userSyntax)
  declarations.findSome? fun stx =>
    let binds : Syntax → Option Name := fun s =>
      if s.isOfKind ``Parser.Term.letId then
        (s.find? (·.isIdent)).map (·.getId.eraseMacroScopes)
      else none
    (stx.find? fun s => (binds s).any capturedNames.contains).bind binds

/-- What `ModelScope.problem?` needs to know of an environment and a Veil model in it. -/
structure ModelScope where
  /-- The environment. -/
  env : Environment
  /-- The name of the model. -/
  model : Name
  /-- The namespaces in which Veil reads the statements of the model: its own and those that enclose it. -/
  namespaces : List Name
  /-- The modules of Veil and those that they import. -/
  veilModules : Std.HashSet Name
  /-- The names below one of `namespaces`, without it, to which `export` gives each constant. -/
  exported : NameMap (List Name)
  /-- Whether the model has a `transition`. -/
  hasTransition : Bool
  /-- The names of the declarations of the model that Veil records, below the name of the model. -/
  declared : NameSet

/-- The scope in which Veil reads the statements of the Veil model `mod` of `env`. -/
meta def ModelScope.of (env : Environment) (mod : Veil.Module) : ModelScope := Id.run do
  let model := mod.name
  let env := env.setExporting false
  let mut namespaces := []
  let mut ns := model
  while !ns.isAnonymous do
    namespaces := ns :: namespaces
    ns := ns.getPrefix
  let modules := env.header.moduleNames
  let mut veilModules : Std.HashSet Name := {}
  let mut pending := modules.filter (·.getRoot == `Veil)
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if veilModules.contains name then continue
    veilModules := veilModules.insert name
    if let some idx := env.getModuleIdx? name then
      if let some data := env.header.moduleData[idx.toNat]? then
        pending := pending ++ data.imports.map (·.module)
  let exported := (aliasExtension.getState env).fold (init := {}) fun map short constants =>
    namespaces.foldl (init := map) fun map ns =>
      if ns.isPrefixOf short && ns != short then
        constants.foldl (fun map c => map.insert c (short.replacePrefix ns .anonymous :: (map.find? c).getD [])) map
      else map
  let mut declared : NameSet := {}
  for (name, _) in mod._declarations do
    declared := declared.insert name
  let hasTransition := !(transitionsOf mod).isEmpty
  return { env, model, namespaces, veilModules, exported, hasTransition, declared }

/-- Whether `name` is the full name of a constant of Veil, or of a module that Veil imports, such as one of Lean. -/
meta def ModelScope.isOfVeil (scope : ModelScope) (name : Name) : Bool :=
  match scope.env.getModuleIdxFor? name with
  | some idx => scope.env.header.moduleNames[idx.toNat]?.any scope.veilModules.contains
  | none => false

/--
The constant of Veil or of Lean that Veil means by the name `short`, if there is
one. Veil writes its own constants with their full names, such as
`Veil.letEq`, except those of actions, which it writes from `VeilM` on, such as
`VeilM.assume`.
-/
meta def ModelScope.meantByVeil? (scope : ModelScope) (short : Name) : Option Name :=
  if (capturedNames.contains short.getRoot || (scope.hasTransition && short == `id)) && scope.isOfVeil short then
    some short
  else if short.getRoot == `VeilM && scope.isOfVeil (`Veil ++ short) then some (`Veil ++ short)
  else none

/--
The name of a parameter of the Veil model `mod`, of its state or of one of its
actions that takes the place of a constant where Veil writes one:

- a parameter of the model that is called like a definition of the model, since
  Veil writes the names of these into the statements;
- a parameter of an action that is called like an action or an assertion, since
  Veil writes them into the statement of a verification condition;
- `id` for a parameter or a state component that is seen in a `transition`, around
  which Veil writes it.
-/
meta def ModelScope.capturingParameter? (scope : ModelScope) (mod : Veil.Module) : Option Name :=
  let ofModel := (mod.parameters.filter (fun p => !(p.kind matches .sort _))).map (·.name)
  let ofActions := mod.procedures.flatMap (·.params.map (·.name))
  let written := mod.procedures.map (·.name) ++ mod.assertions.map (·.name)
  let atTransitions := if scope.hasTransition then
    ofModel ++ mod.signature.map (·.name) ++ (transitionsOf mod).flatMap (·.params.map (·.name)) else #[]
  let definitions := written ++ mod.temporalProperties.map (·.name) ++
    mod._derivedDefinitions.valuesArray.map (·.name)
  (ofModel.find? definitions.contains) <|> (ofActions.find? written.contains) <|>
    (atTransitions.find? (· == `id))

/--
One of `capturedNames` that `e` gives to a variable that it binds, and that takes the place of a
constant: of a parameter, a field of the state or a local variable. A variable
that is a type, such as one of the types of the model, takes no place, because it
is not a function and has no fields. Neither does the variable that Veil itself
makes for each action in the definition of a temporal property, whose value is
the transition of the action.
-/
meta def ModelScope.capturingVariable? (scope : ModelScope) (e : Expr) : Option Name :=
  let nameOf : Expr → Option Name
    | .lam n type .. | .forallE n type .. => if type.cleanupAnnotations.isSort then none else some n.eraseMacroScopes
    | .letE n type value .. =>
      let name := n.eraseMacroScopes
      let isTransition := value.getLambdaBody.getAppFn.isConstOf (scope.model ++ name ++ `ext ++ `tr)
      if type.cleanupAnnotations.isSort || isTransition then none else some name
    | _ => none
  (e.find? fun e => (nameOf e).any capturedNames.contains).bind nameOf

/-- The error for a variable called `name` that takes the place of a constant. -/
meta def ModelScope.captured (scope : ModelScope) (name : Name) : String :=
  s!"the Veil model {scope.model} calls a variable '{name}', which is also a name that Veil writes into the model, and so may change what the statements of the model say: give it another name"

/--
What changes the meaning of the statement `statement` of a Veil model, as an
error says it, if anything does: a constant that takes the place of one of Veil's
or Lean's, or a variable that does. It is a constant that the statement uses, directly or
through the definitions of the model, and that has the name by which Veil means
another one, as `meantByVeil?` finds it, on its own, below the name of the model
or of a namespace that encloses it, or through `export`, or a variable with one of
a name that `ModelScope.capturingVariable?` finds, in the statement or in a definition of
the model that it uses.

Veil keeps its statements and what it makes of the actions as text, and reads
them in the namespace of the model. A declaration such
as `M.True` would so change what a statement of the model `M` says. A name of
the project itself, such as `State` for a definition of its own, is not one that
Veil means.
-/
meta def ModelScope.problem? (scope : ModelScope) (statement : Expr) : Option String := Id.run do
  if let some bound := scope.capturingVariable? statement then return some (scope.captured bound)
  let mut seen : NameSet := {}
  let mut pending := statement.getUsedConstants
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let written := privateToUserName name
    let below := scope.namespaces.filterMap fun ns =>
      if ns.isPrefixOf written && ns != written then some (written.replacePrefix ns .anonymous) else none
    let own := if scope.isOfVeil name then [] else [written]
    for short in own ++ below ++ (scope.exported.find? name).getD [] do
      if let some meant := scope.meantByVeil? short then
        if meant != name then
          return some s!"'{written}' hides '{meant}' in the Veil model {scope.model}, and so changes what the statements of the model say: give it another name"
    if scope.model.isPrefixOf written then
      if let some info := scope.env.find? name then
        -- Lean names the arguments of what it derives from an inductive type, such
        -- as `Label.casesOn`, after its constructors; Veil writes nothing there.
        let isDerived := !scope.declared.contains (written.replacePrefix scope.model .anonymous) &&
          (!info.isDefinition || isAuxRecursor scope.env name || isNoConfusion scope.env name ||
          (name matches .str _ "noConfusionType" && (scope.env.find? name.getPrefix).any (·.isInductive)))
        for e in #[info.type] ++ info.value?.toArray do
          if !isDerived then
            if let some bound := scope.capturingVariable? e then return some (scope.captured bound)
          pending := pending ++ e.getUsedConstants
  return none

/-- Whether `thm` is a theorem that states what `statement` elaborates to, in the scope `scope` of a Veil model, which has no holes, unfolding only reducible definitions. Fails when a declaration changes what `statement` says. -/
meta def theoremStates (scope : ModelScope) (thm : Name) (statement : TermElabM Expr) : CommandElabM Bool := do
  unless (← getEnv).contains thm && (← isTheorem thm) do return false
  liftTermElabM do
    let expected ← Term.withSynthesize statement
    let expected ← instantiateMVars expected
    if expected.hasExprMVar || expected.hasSorry then return false
    if let some problem := scope.problem? expected then throwError problem
    let type ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels thm)
    Meta.withReducible (Meta.isDefEq type expected)

/--
The verification conditions of the Veil model `mod`, as `veilConditionTheorems`
gives them, that no theorem proves: there is none of the name, or it does not
state what Veil states for the condition.
-/
meta def unprovedConditions (scope : ModelScope) (mod : Veil.Module) : CommandElabM (Array Name) := do
  let names ← veilConditionTheorems mod
  let mgr ← Veil.Verifier.readVCManager
  let mut unproved := #[]
  for vcId in mgr.vcIdsInDependencyOrder fun _ => true do
    let some vc := mgr.nodes[vcId]? | continue
    let name := mod.name ++ vc.name
    if names.contains name && !(← theoremStates scope name vc.toVCStatement.type) then
      unproved := unproved.push name
  return unproved

open scoped Veil in
/-- The statement that `prove_temporal_by` proves for the temporal property `property`, as Veil gives it. -/
meta def temporalStatement (property : Ident) : CommandElabM Term :=
  `(temporal_theorem_body_of% $property)

/-- The name of the definition that Veil makes of a formula after `as`, below the name of the model. It is removed again. -/
meta def formulaName : Name := `__kukw_formula

open scoped Veil in
/--
Whether the formula `formula` is the one of the temporal property `property` of
the Veil model `mod`. Veil reads the formula as it reads that of `temporal`: its
definition is made with that command, and removed again. The two definitions are
compared, unfolding only reducible definitions.
-/
meta def isFormulaOf (mod : Veil.Module) (property : Name) (formula : TSyntax `tlfml) :
    CommandElabM Bool := do
  let env ← getEnv
  try
    abortOnError do
      let target := mkIdent `verify
      let name := mkIdent formulaName
      withRef formula <| elabCommand (← `(command| temporal (only := $target) [$name:ident] $formula))
    let some written := (← getEnv).find? (mod.name ++ formulaName)
      | throwErrorAt formula "Veil gives this formula no definition"
    let some own := (← getEnv).find? property | return false
    let (some written, some own) := (written.value?, own.value?) | return false
    liftTermElabM <| Meta.withReducible <| Meta.isDefEq own written
  finally
    setEnv env

-- kukw: implements TRACE_001, TRACE_002, VIEW_001
/--
Links the temporal property written at `declStx`, of the Veil model that is being
elaborated, to the criterion of `link`, which is to be proved, with its formula
`formula`. The property is proved with `prove_temporal_by`, and the model has no
trusted invariant, a proof with `prove_progress_by`, and a theorem for each of
its verification conditions.
-/
meta def elabFormulaLink (link : TraceLink) (formula : TSyntax `tlfml) (declStx : Ident) :
    CommandElabM Unit := do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
  let name := privateToUserName decl
  let some (mod, property) ← veilTemporalProperty? decl
    | throwErrorAt declStx "'{name}' is not a temporal property of the Veil model in which it is linked: a formula after `as` is that of a property declared with `temporal`"
  requireModelNamespace mod declStx "a link with a formula"
  unless mod.trustedInvariants.isEmpty do
    let trusted := ", ".intercalate (mod.trustedInvariants.map (toString ·.name)).toList
    throwErrorAt declStx "Veil assumes the trusted invariant {trusted} of the model without a proof, so '{name}' is not proved: declare it with `invariant`"
  unless ← isFormulaOf mod decl formula do
    throwErrorAt formula "the formula is not that of the temporal property '{name}': write it as the property states it"
  let scope := ModelScope.of (← getEnv) mod
  if let some captured := capturingLet? mod <|> scope.capturingParameter? mod then
    throwErrorAt declStx (scope.captured captured)
  let proof := decl ++ `_proof
  let stated ← temporalStatement (mkIdentFrom declStx property.name)
  unless ← theoremStates scope proof (Term.elabType stated) do
    throwErrorAt declStx "'{name}' is not proved: prove it with `prove_temporal_by [{property.name}]` before the link"
  let progress := mod.name ++ progressTheoremName
  let (binders, conclusion) ← progressStatement mod
  let everyState ← `(∀ $binders*, $conclusion)
  unless ← theoremStates scope progress (Term.elabType everyState) do
    throwErrorAt declStx "a formula speaks of infinite runs only, and nothing proves that every state of the model has a next one: prove it with `prove_progress_by` before the link"
  let conditions ← veilConditionTheorems mod
  let missing ← unprovedConditions scope mod
  if conditions.isEmpty || !missing.isEmpty then
    let names := ", ".intercalate (missing.map (toString ∘ privateToUserName)).toList
    throwErrorAt declStx "the invariants of the model are not proved{if missing.isEmpty then "" else s!": nothing proves the verification conditions {names}"}: run `#gen_theorems` before the link"
  modifyEnv (traceLinkExt.addEntry · { link with
    decl, hasProposition := true, modelProof := some conditions
    temporalProof := some #[proof, progress], text := ← writtenText formula })

/-! ## The links -/

-- kukw: implements REQ_002, TRACE_001
/-- The acceptance criterion written at `criterionStx`, which must be declared and not withdrawn. -/
meta def resolveCriterion (criterionStx : Ident) : CommandElabM Criterion := do
  let withdrawn := withdrawnRequirementIds (← getEnv)
  for name in [criterionStx.getId, criterionStx.getId.getPrefix] do
    if withdrawn.contains name then
      throwErrorAt criterionStx "requirement '{name}' is withdrawn: a spec does not link to it"
  let criterion ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo criterionStx
  let env ← getEnv
  if withdrawn.contains criterion then
    throwErrorAt criterionStx "requirement '{criterion}' is withdrawn: a spec does not link to it"
  if (requirementIds env).contains criterion then
    throwErrorAt criterionStx "'{criterion}' is a requirement: link one of its acceptance criteria, `{criterion}.<name>`"
  let some entry := (criteria env).find? (·.fullName == criterion)
    | throwErrorAt criterionStx "'{criterion}' is not an acceptance criterion: name one as `<ID>.<name>`, declared with `requirement`"
  return entry

/-- Whether the name written after `formalizes` is that of a term: one identifier, unless it has the form of the ID of a requirement. -/
meta def namesTerm (stx : Ident) : Bool :=
  stx.getId.isAtomic && (splitRequirementId? stx.getId.toString).isNone

-- kukw: implements TRACE_001, TRACE_002, TRACE_006, VIEW_001
@[command_elab formalizesFormulaCmd, inherit_doc formalizesCmd]
meta def elabFormalizesFormula : CommandElab := fun stx => do
  let criterionStx : Ident := ⟨stx[1]⟩
  let formula : TSyntax `tlfml := ⟨stx[3]⟩
  let declStxs : Array Ident := stx[5].getSepArgs.map (⟨·⟩)
  if namesTerm criterionStx then
    elabTermLink criterionStx (some formula) declStxs
    return
  let entry ← resolveCriterion criterionStx
  let criterion := entry.fullName
  unless entry.level == .proved do
    throwErrorAt formula "'{criterion}' is not to be proved, so a link to it states no formula: write `formalizes {criterion} with <declaration>`"
  if h : declStxs.size = 1 then
    elabFormulaLink { requirementId := entry.requirementId, criterion, decl := .anonymous } formula declStxs[0]
  else
    throwErrorAt stx[5] "a link with `as` names one temporal property, whose formula it states: write one link for each"

-- kukw: implements REQ_002, TRACE_001, TRACE_002, TRACE_006, VIEW_001; follows RequirementIds.link
@[command_elab formalizesCmd, inherit_doc formalizesCmd]
meta def elabFormalizes : CommandElab := fun stx => do
  let criterionStx : Ident := ⟨stx[1]⟩
  let proposition? : Option Term := if stx[2].getNumArgs == 0 then none else some ⟨stx[2][1]⟩
  let declStxs : Array Ident := stx[4].getSepArgs.map (⟨·⟩)
  if namesTerm criterionStx then
    elabTermLink criterionStx (proposition?.map (·.raw)) declStxs
    return
  let entry ← resolveCriterion criterionStx
  let criterion := entry.fullName
  let link : TraceLink := { requirementId := entry.requirementId, criterion, decl := .anonymous }
  match proposition? with
  | some proposition =>
    if h : declStxs.size = 1 then
      let declStx := declStxs[0]
      let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
      unless ← isTheorem decl do
        if ← isVeilClaim decl then
          throwErrorAt declStx "'{privateToUserName decl}' is a property of a Veil model: `as` states the formula of a temporal property, such as `□ ⌜ … ⌝`, in a link to a criterion to be proved"
        throwErrorAt declStx "'{privateToUserName decl}' is not a theorem: `as` states the proposition that a theorem proves"
      liftTermElabM do
        let expected ← Term.elabType proposition
        Term.synthesizeSyntheticMVarsNoPostponing
        let expected ← instantiateMVars expected
        if expected.hasExprMVar then
          throwErrorAt proposition "the proposition has holes: state it in full, as theorem '{privateToUserName decl}' states it"
        let type ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels decl)
        -- Only reducible definitions are unfolded, such as `>` for `<`, so that
        -- the proposition states what the theorem states, not what it computes to.
        unless ← Meta.withReducible (Meta.isDefEq type expected) do
          throwErrorAt proposition "theorem '{privateToUserName decl}' does not prove the proposition: it proves{indentExpr type}"
      let text ← writtenText proposition
      modifyEnv (traceLinkExt.addEntry · { link with decl, hasProposition := true, text })
    else
      throwErrorAt stx[4] "a link with `as` names one theorem, which proves the proposition: write one link for each proposition"
  | none =>
    for declStx in declStxs do
      let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
      if ← isTheorem decl then
        throwErrorAt declStx "state the proposition that theorem '{privateToUserName decl}' proves: `formalizes {criterion} as <proposition> with {privateToUserName decl}`"
      let modelProof ← veilModelProof? decl
      if entry.level == .proved && (modelProof.isSome || (← veilTemporalProperty? decl).isSome) then
        throwErrorAt declStx "'{criterion}' is to be proved: link a temporal property of the model with its formula, `formalizes {criterion} as <formula> with <property>`, not '{privateToUserName decl}' alone"
      unless modelProof.isSome || (← isVeilModelDeclaration decl) do
        let env ← getEnv
        if let some model := (veilPropertyModel? env decl) <|> (veilTemporalModel? env decl) then
          throwErrorAt declStx "'{privateToUserName decl}' is declared in Veil model {privateToUserName model}: link it to a criterion inside the model"
        throwErrorAt declStx "'{privateToUserName decl}' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and a definition to a term of the glossary, `formalizes <term> with {privateToUserName decl}`"
      let text ← if modelProof.isSome then veilPropertyText? decl else veilDeclarationText? decl
      modifyEnv (traceLinkExt.addEntry · { link with decl, modelProof, text })

end Kukw

end
