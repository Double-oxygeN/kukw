module

public import Lean
public import Kukw.Requirement
public import Kukw.TraceLink.Basic
public meta import Kukw.Requirement.Basic
public meta import Kukw.TraceLink.Basic
public meta import Veil
public import Kukw.VeilDeclarations
public import Kukw.VeilModel
public import Kukw.VeilNames
public import Kukw.VeilState
public meta import Kukw.VeilDeclarations
public meta import Kukw.VeilModel
public meta import Kukw.VeilNames
public meta import Kukw.VeilState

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

A criterion states a claim, so nothing else is linked to it. The type that
represents what a term of the glossary names is linked to the term, by its
reference name, in the module that declares the type:

```lean
abbrev NextNumber := { n : Nat // 0 < n }
formalizes next_number with NextNumber
```

A term has one type in all specs. In a Veil model, the type is given by a
`ghost function`, which may speak of the state:

```lean
ghost function Leader : Type := { n : node // leader n }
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

-- kukw: implements TRACE_001.accepts_link, TRACE_006.accepts_link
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

With the reference name of a term of the glossary, links to the term the one type
that represents what the term names, in the module that declares the type.

```lean
formalizes CORE_001.one_leader with single_leader, unique_ids
formalizes CORE_001.elected_once as □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝)) with elected_once
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
formalizes next_number with NextNumber
```
-/
syntax (name := formalizesCmd) (priority := high) "formalizes " ident (&" as " term)? " with " ident,+ : command

-- kukw: implements TRACE_001.accepts_link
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

-- kukw: implements TRACE_002.veil_proof; follows RequirementProofs.mem_proof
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
  let some mod ← currentModel?
    | return none
  let isProperty := mod.assertions.any fun assertion =>
    (assertion.kind matches .invariant | .safety) && mod.name ++ assertion.name == decl
  if isProperty then some <$> veilConditionTheorems mod else return none

/-- When `decl` is a temporal property of the Veil model that is being elaborated, the model and the property. -/
meta def veilTemporalProperty? (decl : Name) :
    CommandElabM (Option (Veil.Module × Veil.TemporalProperty)) := do
  let some mod ← currentModel?
    | return none
  return (mod.temporalProperties.find? (mod.name ++ ·.name == decl)).map (mod, ·)

-- kukw: implements VIEW_001.formal_definitions
/--
The text of the syntax `stx` as the source being elaborated writes it, from its
first token to its last, without the whitespace and the comments around it.
-/
meta def writtenText (stx : Syntax) : CommandElabM (Option String) := do
  let (some start, some stop) := (stx.getPos?, stx.getTailPos?)
    | return none
  return some (String.Pos.Raw.extract (← getFileMap).source start stop)

/--
The text of the source being elaborated from `start` to `stop`, with the lines
after the first without the indentation of the column of `start`, so that its
lines keep their layout relative to each other.
-/
meta def textBetween (start stop : String.Pos.Raw) : CommandElabM String := do
  let fileMap ← getFileMap
  let column := (fileMap.toPosition start).column
  let dedent (line : String) : String :=
    (line.drop (min column (line.toList.takeWhile (· == ' ')).length)).toString
  return match (String.Pos.Raw.extract fileMap.source start stop).splitOn "\n" with
    | first :: rest => "\n".intercalate (first :: rest.map dedent)
    | [] => ""

-- kukw: implements VIEW_001.formal_definitions
/-- The text of the declaration `stx` as the source being elaborated writes it, from its first token to its last, laid out as `textBetween` gives it. -/
meta def writtenDeclaration (stx : Syntax) : CommandElabM (Option String) := do
  let (some start, some stop) := (stx.getPos?, stx.getTailPos?)
    | return none
  return some (← textBetween start stop)

-- kukw: implements VIEW_001.formal_definitions
/--
When `decl` is a property or an invariant of the Veil model that is being
elaborated, its expression, as the model writes it.
-/
meta def veilPropertyText? (decl : Name) : CommandElabM (Option String) := do
  let some mod ← currentModel?
    | return none
  let some assertion := mod.assertions.find? fun assertion =>
      (assertion.kind matches .invariant | .safety) && mod.name ++ assertion.name == decl
    | return none
  writtenText assertion.term

-- kukw: implements TRACE_001.rejects_definition
/--
Whether `decl` is a declaration of the Veil model that is being elaborated, as
Veil records the declarations of the model, such as a property, an action, a
ghost relation or a definition that Veil derives from them. The theorems that
`#gen_theorems` adds are not declarations of the model.
-/
meta def isVeilModelDeclaration (decl : Name) : CommandElabM Bool := do
  let some mod ← currentModel?
    | return false
  -- Veil records the declarations by their names below the model, which may
  -- have several components, such as `set_flag.ext`.
  return mod.name.isPrefixOf decl && decl != mod.name &&
    mod._declarations.contains (decl.replacePrefix mod.name .anonymous)

-- kukw: implements VIEW_001.formal_definitions
/--
When `decl` is an action, a transition, a procedure, the initializer, an
assumption or a trusted invariant of the Veil model that is being elaborated,
its declaration, as the model writes it. Veil keeps the syntax of these, but
not of a ghost relation or of the definitions that it derives.
-/
meta def veilDeclarationText? (decl : Name) : CommandElabM (Option String) := do
  let some mod ← currentModel?
    | return none
  if let some p := mod.procedures.find? (mod.name ++ ·.name == decl) then
    return ← writtenDeclaration p.userSyntax
  if let some a := mod.assertions.find? fun a =>
      (a.kind matches .assumption | .trustedInvariant) && mod.name ++ a.name == decl then
    return ← writtenDeclaration a.userSyntax
  return none

-- kukw: implements TRACE_006.rejects_other_declaration
/--
Whether `decl` is a property, a temporal property or a trusted invariant of a
Veil model: of the one that is being elaborated, or of another one, as
`veilPropertyModel?` and `veilTemporalModel?` find it.
-/
meta def isVeilClaim (decl : Name) : CommandElabM Bool := do
  if let some mod ← currentModel? then
    if mod.assertions.any fun a =>
        (a.kind matches .invariant | .safety | .trustedInvariant) && mod.name ++ a.name == decl then
      return true
    if mod.temporalProperties.any (mod.name ++ ·.name == decl) then
      return true
  let env ← getEnv
  return (veilPropertyModel? env decl).isSome || (veilTemporalModel? env decl).isSome

-- kukw: implements TRACE_001.proposition_needed, TRACE_006.rejects_other_declaration
/--
Whether the declaration `decl` was declared as a theorem. While elaborating, a
theorem of an imported module whose proof is not exported is seen as an axiom,
and so is a definition whose value is not exported, so the kind that Lean
records for the original declaration tells them apart.
-/
meta def isTheorem (decl : Name) : CommandElabM Bool :=
  return wasOriginallyTheorem (← getEnv) decl

-- kukw: implements TRACE_006.rejects_other_declaration
/--
Whether `decl` is a type, or gives one for its parameters, such as a structure
with a parameter or a `ghost function` whose result is a type. A proposition is
no type here, and neither is a function that gives one.
-/
meta def isType (decl : Name) : CommandElabM Bool :=
  liftTermElabM do
    Meta.forallTelescopeReducing (← getConstInfo decl).type fun _ result => do
      let .sort level ← Meta.whnf result | return false
      return !level.normalize.isZero

/-- The module that declares `decl`, when it is not the module that is being elaborated. -/
meta def otherModule? (decl : Name) : CommandElabM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? decl).map fun idx => env.header.moduleNames[idx.toNat]!

/--
The position in `source` after the block comment that starts at `start`, and
after the whitespace that follows it, or `start` when no block comment starts
there. Block comments may be nested, as in Lean.
-/
meta partial def skipBlockComment (source : String) (start : String.Pos.Raw) : String.Pos.Raw :=
  let isAt (pos : String.Pos.Raw) (a b : Char) := pos.get source == a && (pos.next source).get source == b
  let rec skipSpace (pos : String.Pos.Raw) : String.Pos.Raw :=
    if !pos.atEnd source && (pos.get source).isWhitespace then skipSpace (pos.next source) else pos
  let rec skip (pos : String.Pos.Raw) (depth : Nat) : String.Pos.Raw :=
    if pos.atEnd source then pos
    else if isAt pos '-' '/' then
      let after := (pos.next source).next source
      if depth == 1 then skipSpace after else skip after (depth - 1)
    else if isAt pos '/' '-' then skip ((pos.next source).next source) (depth + 1)
    else skip (pos.next source) depth
  if isAt start '/' '-' then skip ((start.next source).next source) 1 else start

-- kukw: implements VIEW_001.formal_definitions
/--
The declaration of the type `decl` of the module that is being elaborated as the
source writes it, without its doc comment. That of a `ghost function` is recorded
by `elabGhostFunction`.
-/
meta def typeText? (decl : Name) : CommandElabM (Option String) := do
  if let some text := (ghostFunctionTextExt.getState (← getEnv)).find? decl then return some text
  let some ranges ← findDeclarationRanges? decl | return none
  let fileMap ← getFileMap
  let start := skipBlockComment fileMap.source (fileMap.ofPosition ranges.range.pos)
  return some (← textBetween start (fileMap.ofPosition ranges.range.endPos))

-- kukw: implements VIEW_001.formal_definitions
open Veil in
/--
Records the text of a `ghost function`, whose place and syntax Veil does not keep,
because a type that it gives is shown as the spec writes it. Its place is not
recorded as that of a declaration of Lean: `Kukw.VeilState` would then take what
Veil derives from it for a part of what the spec writes.
-/
@[command_elab Veil.ghostFunctionDefinition]
meta def elabGhostFunction : CommandElab := fun stx => do
  Veil.elabGhostDefinition stx
  let some mod ← currentModel? | return
  let some text ← writtenDeclaration stx | return
  modifyEnv (ghostFunctionTextExt.modifyState · (·.insert (mod.name ++ stx[3].getId) text))

-- kukw: implements TRACE_006.links, TRACE_006.rejects_other_link, TRACE_006.rejects_other_declaration, TRACE_006.rejects_outside, TRACE_006.rejects_name, TRACE_006.rejects_second_link
/--
Links the type written in `declStxs` to the term whose reference name is written
at `termStx`. `proposition?` is the proposition after `as`, which such a link
does not have.
-/
meta def elabTermLink (termStx : Ident) (proposition? : Option Syntax) (declStxs : Array Ident) :
    CommandElabM Unit := do
  let term := termStx.getId
  resolveTerm termStx term "; an acceptance criterion is written `<ID>.<name>`"
  if let some proposition := proposition? then
    throwErrorAt proposition "a link to a term has no `as`: a term states no proposition, so write `formalizes {term} with <type>`"
  let declStx := declStxs[0]!
  if h : 1 < declStxs.size then
    throwErrorAt declStxs[1] "a link to a term names one type, which represents what the term names: when '{term}' stands for several things, define one type for them"
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
  let name := privateToUserName decl
  let claim? ← if ← isTheorem decl then pure (some "a theorem")
    else if ← isVeilClaim decl then pure (some "a property or a trusted invariant of a Veil model")
    else pure none
  if let some claim := claim? then
    throwErrorAt declStx "'{name}' is {claim}, which states a claim: link it to an acceptance criterion, and to the term '{term}' the type that represents it"
  unless ← isType decl do
    throwErrorAt declStx "'{name}' is not a type: link to the term '{term}' a type that represents it, such as `abbrev T := \{ x : α // p x }`, or, in a Veil model, a `ghost function` that gives a type"
  if let some declaredIn := ← otherModule? decl then
    throwErrorAt declStx "'{name}' is declared in {declaredIn}: a type is linked in the module that declares it, so link it there, or declare what represents '{term}' here, such as with `abbrev`, and link that"
  unless isPlainName name do
    throwErrorAt declStx "'{name}' has a name that needs `«»`, which a `kukw:` comment cannot name, so that no implementation could follow it: give it a name of identifiers without `«»`"
  if let some other := (termLinks (← getEnv)).find? (·.term == term) then
    throwErrorAt declStx "the term '{term}' is already linked to '{privateToUserName other.decl}': one type represents a term in all specs"
  modifyEnv (specLinkExt.addEntry · (.term { term, decl, text := ← typeText? decl }))

/-! ## The proof of a temporal property -/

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

-- kukw: implements TRACE_001.rejects_other_link
/--
Fails unless the current namespace is that of the Veil model `mod`. Veil finds
the definitions of a model by their short names, so a namespace opened inside the
model could have others of the same names.
-/
meta def requireModelNamespace (mod : Veil.Module) (ref : Syntax) (what : String) : CommandElabM Unit := do
  unless (← getCurrNamespace) == mod.name do
    throwErrorAt ref "{what} is written directly in the Veil model {mod.name}, not in a namespace opened inside it"

-- kukw: implements TRACE_001.accepts_progress
@[command_elab proveProgressBy, inherit_doc proveProgressBy]
meta def elabProveProgressBy : CommandElab := fun stx => do
  let some mod ← currentModel?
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

-- kukw: implements TRACE_001.parameter_names
/--
The name of a parameter of the Veil model `mod`, or of one of its actions, that is
also the name of a definition of the model that Veil names where the parameter is
seen: for a parameter of the model, any definition, and for one of an action, the
action itself, an invariant or a property. Veil writes both by the same name, so
what it means cannot be told from the name.
-/
meta def ambiguousParameter? (mod : Veil.Module) : Option Name :=
  let ofModel := (mod.parameters.filter fun p => !(p.kind matches .sort _)).map (·.name)
  let written := mod.invariants.map (·.name) ++ #[Veil.assembledAssumptionsName, Veil.assembledInvariantsName]
  let definitions := mod.procedures.map (·.name) ++ mod.assertions.map (·.name) ++
    mod.temporalProperties.map (·.name) ++ mod._derivedDefinitions.valuesArray.map (·.name)
  (ofModel.find? definitions.contains) <|> mod.procedures.findSome? fun procedure =>
    (procedure.params.map (·.name)).find? fun name => name == procedure.name || written.contains name

-- kukw: implements TRACE_001.no_lost_declaration
/--
Fails unless `#gen_spec` holds for the rest of the Veil model `mod`, one of whose
properties is linked with its formula at `ref`. Veil keeps the model in the scope of
the command, so when `#gen_spec` is in a `section`, Veil has forgotten it after this
section, and takes further actions, about which nothing is proved.
-/
meta def requireSpecKept (mod : Veil.Module) (ref : Syntax) : CommandElabM Unit := do
  let scopes := (Veil.localEnv.ext.getState (← getEnv)).stateStack
  let models := scopes.filterMap (·.state.currentModule)
  if models.any fun outer => outer.name == mod.name && outer._specFinalizedAt.isNone then
    throwErrorAt ref "Veil forgets the `#gen_spec` of the model {mod.name} when the scope in which it is written ends, and takes further declarations then: write `#gen_spec` directly in the model, not in a `section` opened inside it"

/-- Whether `thm` is a theorem that states what `statement` elaborates to, which has no holes, unfolding only reducible definitions. -/
meta def theoremStates (thm : Name) (statement : TermElabM Expr) : CommandElabM Bool := do
  unless (← getEnv).contains thm && (← isTheorem thm) do return false
  liftTermElabM do
    let expected ← Term.withSynthesize statement
    let expected ← instantiateMVars expected
    if expected.hasExprMVar || expected.hasSorry then return false
    let type ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels thm)
    Meta.withReducible (Meta.isDefEq type expected)

/--
The verification conditions of the Veil model `mod`, as `veilConditionTheorems`
gives them, that no theorem proves: there is none of the name, or it does not
state what Veil states for the condition.
-/
meta def unprovedConditions (mod : Veil.Module) : CommandElabM (Array Name) := do
  let names ← veilConditionTheorems mod
  let mgr ← Veil.Verifier.readVCManager
  let mut unproved := #[]
  for vcId in mgr.vcIdsInDependencyOrder fun _ => true do
    let some vc := mgr.nodes[vcId]? | continue
    let name := mod.name ++ vc.name
    if names.contains name && !(← theoremStates name vc.toVCStatement.type) then
      unproved := unproved.push name
  return unproved

open scoped Veil in
/-- The statement that `prove_temporal_by` proves for the temporal property `property`, as Veil gives it. -/
meta def temporalStatement (property : Ident) : CommandElabM Term :=
  `(temporal_theorem_body_of% $property)

/-- The name of the definition that Veil makes of a formula after `as`, below the name of the model. It is removed again. -/
meta def formulaName : Name := `__kukw_formula

-- kukw: implements TRACE_001.formula_checked
open scoped Veil in
/--
The definition that Veil gives to the formula `formula`, when it is the one of the
temporal property `property` of the Veil model `mod`. Veil reads the formula as it reads that of `temporal`: its
definition is made with that command, and removed again. The two definitions are
compared, unfolding only reducible definitions.
-/
meta def formulaOf? (mod : Veil.Module) (property : Name) (formula : TSyntax `tlfml) :
    CommandElabM (Option Expr) := do
  let env ← getEnv
  try
    abortOnError do
      let target := mkIdent `verify
      let name := mkIdent formulaName
      withRef formula <| elabCommand (← `(command| temporal (only := $target) [$name:ident] $formula))
    let some written := (← getEnv).find? (mod.name ++ formulaName)
      | throwErrorAt formula "Veil gives this formula no definition"
    let some own := (← getEnv).find? property | return none
    let (some written, some own) := (written.value?, own.value?) | return none
    return if ← liftTermElabM <| Meta.withReducible <| Meta.isDefEq own written then some written else none
  finally
    setEnv env

-- kukw: implements TRACE_001.formula_proved, TRACE_001.progress_needed, TRACE_001.no_trusted_invariant, TRACE_002.veil_proof; follows RequirementProofs.complete_temporal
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
  if let some problem := ← VeilDeclarations.problem? mod then throwErrorAt declStx problem
  requireSpecKept mod declStx
  unless mod.trustedInvariants.isEmpty do
    let trusted := ", ".intercalate (mod.trustedInvariants.map (toString ·.name)).toList
    throwErrorAt declStx "Veil assumes the trusted invariant {trusted} of the model without a proof, so '{name}' is not proved: declare it with `invariant`"
  let some written ← formulaOf? mod decl formula
    | throwErrorAt formula "the formula is not that of the temporal property '{name}': write it as the property states it"
  if let some name := ambiguousParameter? mod then
    throwErrorAt declStx "the Veil model {mod.name} has a parameter '{name}' and a definition of the same name, so that a statement of the model may say something else than it seems to: give one of them another name"
  let proof := decl ++ `_proof
  let stated ← temporalStatement (mkIdentFrom declStx property.name)
  unless ← theoremStates proof (Term.elabType stated) do
    throwErrorAt declStx "'{name}' is not proved: prove it with `prove_temporal_by [{property.name}]` before the link"
  let progress := mod.name ++ progressTheoremName
  let (binders, conclusion) ← progressStatement mod
  let everyState ← `(∀ $binders*, $conclusion)
  unless ← theoremStates progress (Term.elabType everyState) do
    throwErrorAt declStx "a formula speaks of infinite runs only, and nothing proves that every state of the model has a next one: prove it with `prove_progress_by` before the link"
  let conditions ← veilConditionTheorems mod
  let missing ← unprovedConditions mod
  if conditions.isEmpty || !missing.isEmpty then
    let names := ", ".intercalate (missing.map (toString ∘ privateToUserName)).toList
    throwErrorAt declStx "the invariants of the model are not proved{if missing.isEmpty then "" else s!": nothing proves the verification conditions {names}"}: run `#gen_theorems` before the link"
  if let some problem := VeilNames.problem? mod then throwErrorAt declStx problem
  if let some problem := ← VeilState.problem? mod then throwErrorAt declStx problem
  modifyEnv (specLinkExt.addEntry · (.criterion { link with
    decl, linked := .temporal #[proof, progress] conditions, text := ← writtenText formula
    names := statedNames written mod.name }))

/-! ## The links -/

-- kukw: implements REQ_002.no_link_to_withdrawn, TRACE_001.unresolved, TRACE_001.rejects_other_link; follows RequirementIds.links_not_withdrawn, RequirementIds.links_declared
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

-- kukw: implements TRACE_006.one_identifier
/-- Whether the name written after `formalizes` is that of a term: one identifier, unless it has the form of the ID of a requirement. -/
meta def namesTerm (stx : Ident) : Bool :=
  stx.getId.isAtomic && (splitRequirementId? stx.getId.toString).isNone

-- kukw: implements TRACE_001.formula_needed, TRACE_001.rejects_other_link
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

-- kukw: implements TRACE_001.links, TRACE_001.rejects_other_link, TRACE_001.rejects_definition, TRACE_001.proposition_checked, TRACE_001.proposition_needed, TRACE_001.formula_needed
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
      let names ← liftTermElabM do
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
        return statedNames expected
      let text ← writtenText proposition
      modifyEnv (specLinkExt.addEntry · (.criterion { link with decl, linked := .theorem, text, names }))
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
        throwErrorAt declStx "'{privateToUserName decl}' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and the type that represents a term of the glossary to the term, `formalizes <term> with <type>`"
      let text ← if modelProof.isSome then veilPropertyText? decl else veilDeclarationText? decl
      -- A property states a claim, and any other declaration of a model none.
      let env ← getEnv
      let claim? := if modelProof.isSome then (env.find? decl).bind (·.value?) else none
      let names := claim?.elim #[] (statedNames · decl.getPrefix)
      modifyEnv (specLinkExt.addEntry · (.criterion { link with decl, linked := modelProof.elim .modelDeclaration .property, text, names }))

end Kukw

end
