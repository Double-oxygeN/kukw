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
as `>` for `<`, and the functions that Lean makes for `match`, so that the
proposition says what the theorem says:

```lean
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
```

A criterion states a claim, so nothing else is linked to it. The declaration that
represents what a term of the glossary names is linked to the term, by its
reference name, in the module that declares it:

```lean
abbrev NextNumber := { n : Nat // 0 < n }
formalizes next_number with NextNumber
```

It may be of any kind but one that states a claim: a type, a predicate or another
definition, or, in a Veil model, such as one of a warehouse, an action, a ghost
relation or a component of the state:

```lean
formalizes reserved with reserved_for
formalizes shipment with ship
```

A term has one declaration in all specs, and a declaration represents one term.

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

With the reference name of a term of the glossary, links to the term the one
declaration that represents what the term names, in the module that declares it.
It may be of any kind but one that states a claim.

```lean
formalizes CORE_001.one_leader with single_leader, unique_ids
formalizes CORE_001.elected_once as □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ has_leader ⌝)) with elected_once
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
formalizes next_number with NextNumber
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

-- kukw: follows RequirementProofs.proved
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

-- kukw: end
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

/-- The text of the declaration `stx` as the source being elaborated writes it, from its first token to its last, laid out as `textBetween` gives it. -/
meta def writtenDeclaration (stx : Syntax) : CommandElabM (Option String) := do
  let (some start, some stop) := (stx.getPos?, stx.getTailPos?)
    | return none
  return some (← textBetween start stop)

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

/-- Whether `decl` is an assumption of a Veil model: of the one that is being elaborated, or of another one. -/
meta def isVeilAssumption (decl : Name) : CommandElabM Bool := do
  if let some mod ← currentModel? then
    if mod.assertions.any fun a => (a.kind matches .assumption) && mod.name ++ a.name == decl then
      return true
  return (veilAssumptionModel? (← getEnv) decl).isSome

/--
Whether the declaration `decl` was declared as a theorem. While elaborating, a
theorem of an imported module whose proof is not exported is seen as an axiom,
and so is a definition whose value is not exported, so the kind that Lean
records for the original declaration tells them apart.
-/
meta def isTheorem (decl : Name) : CommandElabM Bool :=
  return wasOriginallyTheorem (← getEnv) decl

/--
What the declaration `decl` is, when it states a claim, so that it represents no
term: a theorem, a property, an assumption or a trusted invariant of a Veil model,
or another declaration whose type is a proposition, such as an axiom. A predicate
states none, because its type is not a proposition.
-/
meta def claimKind? (decl : Name) : CommandElabM (Option String) := do
  if ← isTheorem decl then return some "a theorem"
  if ← isVeilClaim decl then return some "a property or a trusted invariant of a Veil model"
  if ← isVeilAssumption decl then return some "an assumption of a Veil model"
  if ← liftTermElabM do Meta.isProp (← getConstInfo decl).type then
    return some "a declaration whose type is a proposition"
  return none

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

/--
The field of a structure whose name is at `start` in the source being elaborated, with
its type and its default value, or `none` when it is written in another form, such as in
parentheses. Lean records only the place of the name.
-/
meta def fieldText? (start : String.Pos.Raw) : CommandElabM (Option String) := do
  let env ← getEnv
  let source := (← getFileMap).source
  let scope ← getScope
  let context : Parser.ParserModuleContext :=
    { env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let field := (Parser.withPosition Parser.Command.structSimpleBinder).fn.run (Parser.mkInputContext source (← getFileName))
    context (Parser.getTokenTable env) { cache := Parser.initCacheForInput source, pos := start }
  if field.hasError then return none
  let some stop := field.stxStack.back.getTailPos? | return none
  return some (← textBetween start stop)

/--
The declaration `decl` of the module that is being elaborated as the source writes it,
without its doc comment. `component?` is the name of the component of a Veil model whose
field `decl` is. `elabGhost` and `elabGenSpec` record the texts of a model, also for the
links after its end, and Veil keeps those of its components and its actions until then.
-/
meta def declarationText? (decl : Name) (component? : Option Name) : CommandElabM (Option String) := do
  if let some text := (veilTextExt.getState (← getEnv)).find? (component?.getD decl) then return some text
  if let some component := component? then
    let some mod ← currentModel? | return none
    let some declared := mod.signature.find? (mod.name ++ ·.name == component) | return none
    return ← writtenDeclaration declared.userSyntax
  if let some text := ← veilDeclarationText? decl then return some text
  let some ranges ← findDeclarationRanges? decl | return none
  let fileMap ← getFileMap
  if (← getEnv).isProjectionFn decl then
    return ← fieldText? (fileMap.ofPosition ranges.selectionRange.pos)
  let start := skipBlockComment fileMap.source (fileMap.ofPosition ranges.range.pos)
  return some (← textBetween start (fileMap.ofPosition ranges.range.endPos))

open Veil in
/--
Records the text of a ghost relation or a ghost function, whose place and syntax Veil
does not keep, because one that represents a term is shown as the spec writes it. Its
place is not recorded as that of a declaration of Lean: `Kukw.VeilState` would then
take what Veil derives from it for a part of what the spec writes.
-/
@[command_elab Veil.ghostRelationDefinition, command_elab Veil.ghostFunctionDefinition]
meta def elabGhost : CommandElab := fun stx => do
  Veil.elabGhostDefinition stx
  let some mod ← currentModel? | return
  let some text ← writtenDeclaration stx | return
  modifyEnv (veilTextExt.modifyState · (·.insert (mod.name ++ stx[3].getId) text))

open Veil in
/--
Records, at `#gen_spec`, after which the model has no further ones, the texts of the
components and the actions of a Veil model, which Veil forgets at the end of the model.
-/
@[command_elab Veil.genSpec]
meta def elabGenSpec : CommandElab := fun stx => do
  Veil.elabGenSpec stx
  let some mod ← currentModel? | return
  for (name, declared) in mod.signature.map (fun c => (c.name, c.userSyntax)) ++ mod.procedures.map (fun p => (p.name, p.userSyntax)) do
    if let some text := ← writtenDeclaration declared then
      modifyEnv (veilTextExt.modifyState · (·.insert (mod.name ++ name) text))

/--
The declaration written at `stx`, which represents a term. The name of a component of
the state or the theory of a Veil model, such as `reserved_for` inside the model
`Warehouse` or `Warehouse.reserved_for`, is no name of Lean, and gives the field that
Veil makes of it.
-/
meta def resolveTermDeclaration (stx : Ident) : CommandElabM Name := do
  let env ← getEnv
  let written := stx.getId
  match [(← getCurrNamespace) ++ written, written].findSome? (componentField? env) with
  | some field =>
    liftCoreM <| addConstInfo stx field
    return field
  | none => liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx

/--
When the declaration `decl` is what Veil makes of a value of an `enum` of a Veil model, the
`enum`, such as `Warehouse.zone`: a value `chilled` is a field of the class
`Warehouse.zone_EnumClass`, or a constructor of the type of which Veil makes the values
for `#model_check`.
-/
meta def enumOfValue? (env : Environment) (decl : Name) : Option Name := do
  guard (env.isProjectionFn decl || env.find? decl matches some (.ctorInfo _))
  let .str model made := (privateToUserName decl).getPrefix | none
  let written ← ["_EnumClass", "_IndT"].findSome? (made.dropSuffix? ·)
  let enum := model ++ Name.mkSimple written.toString
  guard (env.contains (Veil.Name.toEnumClass enum))
  return enum

/--
Links the declaration written in `declStxs` to the term whose reference name is written
at `termStx`. `proposition?` is the proposition after `as`, which such a link
does not have.
-/
meta def elabTermLink (termStx : Ident) (proposition? : Option Syntax) (declStxs : Array Ident) :
    CommandElabM Unit := do
  let term := termStx.getId
  resolveTerm termStx term "; an acceptance criterion is written `<ID>.<name>`"
  if let some proposition := proposition? then
    throwErrorAt proposition "a link to a term has no `as`: a term states no proposition, so write `formalizes {term} with <declaration>`"
  let declStx := declStxs[0]!
  if h : 1 < declStxs.size then
    throwErrorAt declStxs[1] "a link to a term names one declaration, which represents what the term names: when '{term}' stands for several things, define one declaration for them, or a term for each"
  let decl ← resolveTermDeclaration declStx
  let component? := componentName? (← getEnv) decl
  let name := component?.getD (privateToUserName decl)
  if component?.isNone then
    if let some claim := ← claimKind? decl then
      throwErrorAt declStx "'{name}' is {claim}, which states a claim: link it to an acceptance criterion, and to the term '{term}' the declaration that represents it, such as a type, a predicate or an action"
  if let some enum := enumOfValue? (← getEnv) decl then
    let value := name.componentsRev.head!
    throwErrorAt declStx "'{value}' is a value of the `enum` '{enum}' of a Veil model, for which Veil makes a name that no spec writes: give it a name in the model, such as with `theory ghost relation is_{value} (x : {enum.componentsRev.head!}) := x = {value}`, and link that to the term '{term}'"
  if let some declaredIn := ← otherModule? decl then
    throwErrorAt declStx "'{name}' is declared in {declaredIn}: a declaration is linked in the module that declares it, so link it there, or declare what represents '{term}' here, such as with `abbrev`, and link that"
  unless isPlainName name do
    throwErrorAt declStx "'{name}' has a name that needs `«»`, which a `kukw:` comment cannot name, so that no implementation could follow it: give it a name of identifiers without `«»`"
  let links := termLinks (← getEnv)
  if let some other := links.find? (·.term == term) then
    throwErrorAt declStx "the term '{term}' is already linked to '{privateToUserName other.decl}': one declaration represents a term in all specs"
  let link : TermLink := { term, decl := component?.getD decl, text := ← declarationText? decl component? }
  if let some other := links.find? (·.decl == link.decl) then
    throwErrorAt declStx "'{name}' is already linked to the term '{other.term}': a declaration represents one term, because code that follows it names only the declaration. When both words mean the same, use one term, and otherwise declare what represents '{term}' on its own"
  modifyEnv (specLinkExt.addEntry · (.term link))

/-! ## What a claim writes -/

/-- The names `found`, each with its place in the text, in the order of the places, each name once. Names without a place come first. -/
meta def inWrittenOrder (found : Array (Option String.Pos.Raw × Name)) : Array Name :=
  let place (p : Option String.Pos.Raw × Name) : Nat := p.1.elim 0 (·.byteIdx)
  (found.toList.mergeSort fun a b => place a ≤ place b).foldl (init := #[]) fun names (_, name) =>
    if names.contains name then names else names.push name

/--
Whether the text writes the function that a term with a syntax of the kind `kind`
elaborates to, by its name or with a notation. A term of another kind may elaborate to
something that Lean adds, such as `(x : T)` to a coercion, or `_` to what it finds.
-/
meta def writesFunction (kind : SyntaxNodeKind) : Bool :=
  !(`Lean.Parser).isPrefixOf kind || #[``Parser.Term.dotIdent, ``Parser.Term.proj, Parser.Term.identProjKind,
    ``Parser.Term.structInst, ``Parser.Term.binop, ``Parser.Term.binop_lazy, ``Parser.Term.unop, ``Parser.Term.leftact,
    ``Parser.Term.rightact, ``Parser.Term.binrel, ``Parser.Term.binrel_no_prop].contains kind

/--
Runs `x`, which elaborates a proposition, and gives also the declarations that its
text writes, in the order in which it writes them: those that Lean records for an
identifier, a field or a notation of the text.
-/
meta partial def withWritten (x : TermElabM α) : TermElabM (α × Array Name) := do
  let before ← getInfoState
  modifyInfoState ({ · with enabled := true, trees := {} })
  try
    let result ← x
    let state ← getInfoState
    let found ← state.trees.foldlM (init := #[]) fun found tree => go state.assignment found tree
    return (result, inWrittenOrder found)
  finally
    modifyInfoState fun state => { state with enabled := before.enabled, trees := before.trees ++ state.trees }
where
  /-- Adds to `found` what the tree of Lean's records writes. A hole stands for the tree of a term that was elaborated later. -/
  go (assignment : PersistentHashMap MVarId InfoTree) (found : Array (Option String.Pos.Raw × Name)) :
      InfoTree → TermElabM (Array (Option String.Pos.Raw × Name))
    | .context _ tree => go assignment found tree
    | .hole id => (assignment.find? id).elim (pure found) (go assignment found)
    | .node info children => do
      let name? ← match info with
        | .ofTermInfo term =>
          if writesFunction term.stx.getKind then pure (← instantiateMVars term.expr).getAppFn.constName? else pure none
        | .ofFieldInfo field => pure (some field.projName)
        | _ => pure none
      children.foldlM (go assignment) (name?.elim found fun name => found.push (info.stx.getPos?, name))

/-- Where Lean looks up an identifier of a text. -/
inductive LookUp where
  /-- Among the declarations, or as the name of a variable that the text does not bind itself. -/
  | declaration
  /-- In a type: a constructor such as `.loaded`, or a field such as in `e.field`. -/
  | inType
  /--
  Likewise, but where Lean does not keep it in what it elaborates: a constructor in a
  pattern, or a field of a structure in braces. There the type alone tells of it.
  -/
  | inPattern
  /-- Among the variables that the text binds itself, with fields behind it, such as `i.number`. -/
  | variable

/-- The first part of the name `name`, with its macro scopes, which tell a variable that a macro adds from one that the text names. -/
meta def rootWithScopes (name : Name) : Name :=
  let view := extractMacroScopes name
  { view with name := view.name.getRoot }.review

/--
The names of the variables that `stx` binds: the binders of `∀` or of a function, what
`let` declares, or a pattern. An identifier of a pattern that names a constructor, or
another declaration that a pattern can apply, binds none.
-/
meta partial def boundNames (stx : Syntax) : CommandElabM (Array Name) := do
  match stx with
  | .ident _ _ name _ =>
    if !name.eraseMacroScopes.isAtomic then return #[]
    let env ← getEnv
    let isPattern := (← resolveGlobalName name).any fun (decl, fields) =>
      fields.isEmpty && (env.isConstructor decl || hasMatchPatternAttribute env decl)
    return if isPattern then #[] else #[name]
  | .node _ kind args =>
    if #[``Parser.Term.explicitBinder, ``Parser.Term.implicitBinder, ``Parser.Term.strictImplicitBinder,
        ``Parser.Term.instBinder, ``Parser.Term.typeAscription].contains kind then
      args[1]?.elim (pure #[]) boundNames
    else if kind == ``Parser.Term.dotIdent || kind == ``Parser.Term.structInstLVal then return #[]
    else if kind == ``Parser.Term.namedArgument then args[3]?.elim (pure #[]) boundNames
    else args.flatMapM boundNames
  | _ => return #[]

/--
The identifiers that `stx` writes, in their order, each with where Lean looks it up.
The name of an argument is not among them. The notations of `stx` are replaced by what they stand
for, so that `∀`, functions, `let`, `have` and the patterns of `match` bind all variables.
-/
meta partial def writtenIdents (stx : Syntax) : CommandElabM (Array (Syntax × LookUp)) :=
  go #[] none #[] stx
where
  /-- Adds the identifiers of a syntax to `found`, where the variables `bound` are bound, and all of them looked up as `inside?` says when it is given. -/
  go (bound : Array Name) (inside? : Option LookUp) (found : Array (Syntax × LookUp)) :
      Syntax → CommandElabM (Array (Syntax × LookUp))
    | stx@(.ident _ _ name _) =>
      return found.push (stx, inside?.getD (if bound.contains (rootWithScopes name) then .variable else .declaration))
    | .node _ kind args => do
      if kind == ``Parser.Term.dotIdent then args.foldlM (go bound (some (inside?.getD .inType))) found
      else if kind == ``Parser.Term.structInstLVal then args.foldlM (go bound (some .inPattern)) found
      -- `e.field` and `e |>.field …`.
      else if kind == ``Parser.Term.proj || kind == ``Parser.Term.pipeProj then
        args.zipIdx.foldlM (fun found (arg, i) => go bound (if i == 2 then some .inType else inside?) found arg) found
      -- `(name := e)`.
      else if kind == ``Parser.Term.namedArgument then (args.eraseIdxIfInBounds 1).foldlM (go bound inside?) found
      -- `∀ binders, e`, `fun binders => e` and `(binder) → e`.
      else if let some binders := if kind == ``Parser.Term.forall then args[1]?
          else if kind == ``Parser.Term.basicFun || kind == ``Parser.Term.depArrow then args[0]? else none then
        args.foldlM (go (bound ++ (← boundNames binders)) inside?) found
      -- `| patterns => e`.
      else if kind == ``Parser.Term.matchAlt then
        let bound := bound ++ (← args[1]?.elim (pure #[]) boundNames)
        let found ← args[1]?.elim (pure found) (inPattern bound found)
        (args.extract 2 args.size).foldlM (go bound inside?) found
      -- `let declaration; e` and `have declaration; e`. What is declared is seen only in `e`.
      else if kind == ``Parser.Term.let || kind == ``Parser.Term.have then
        let some (declaration, i) := args.zipIdx.find? (·.1.getKind == ``Parser.Term.letDecl) | args.foldlM (go bound inside?) found
        let written := declaration[0]
        let declared ← boundNames written[0]
        let isPattern := written.getKind == ``Parser.Term.letPatDecl
        let found ← if isPattern then inPattern (bound ++ declared) found written[0] else pure found
        let arguments ← if isPattern then pure #[] else boundNames written[1]
        let found ← (written.getArgs.extract 1 written.getNumArgs).foldlM (go (bound ++ arguments) inside?) found
        (args.extract (i + 1) args.size).foldlM (go (bound ++ declared) inside?) found
      else args.foldlM (go bound inside?) found
    | _ => return found
  /-- `go` for a pattern: `.loaded` in it stands for a constructor that only its type tells of. -/
  inPattern (bound : Array Name) (found : Array (Syntax × LookUp)) (pattern : Syntax) : CommandElabM (Array (Syntax × LookUp)) := do
    return found ++ (← go bound none #[] pattern).map fun
      | (stx, .inType) => (stx, .inPattern)
      | written => written

/-- The action, or the component of the state or the theory, of the Veil model `mod` that the identifier `written` names, or whose field it names, by its name below the model. -/
meta def modelPart? (mod : Veil.Module) (written : Name) : Option Name :=
  let part := (written.eraseMacroScopes.replacePrefix mod.name .anonymous).getRoot
  if mod.signature.any (·.name == part) || mod.procedures.any (·.name == part) then some (mod.name ++ part) else none

/--
The actions, and the components of the state and the theory, of the Veil model `mod`
that `stx`, a formula or the expression of a property, writes. They are found from the
text, because the definition that Veil makes of it holds all components of the model and
the transitions of all actions. A name that Lean looks up in a type or a function is none
of them: a constructor such as `.loaded`, a field, or the name of an argument. Neither is
a variable that `stx` binds. The notations of `stx` are replaced by what they stand for.
-/
meta def writtenParts (mod : Veil.Module) (stx : Syntax) : CommandElabM (Array Name) := do
  return (← writtenIdents stx).foldl (init := #[]) fun found (stx, lookUp) =>
    match if lookUp matches .declaration then modelPart? mod stx.getId else none with
    | some part => if found.contains part then found else found.push part
    | none => found

/-- `stx`, a term, with its notations replaced by what they stand for, as far as they are macros. -/
meta partial def expandNotations (stx : Syntax) : CommandElabM Syntax := do
  let .node info kind args := stx | return stx
  if let some (_, .ok expanded) := ← liftMacroM (expandMacroImpl? (← getEnv) stx) then
    return ← expandNotations expanded
  return .node info kind (← args.mapM expandNotations)

/--
What `stx`, a formula or the expression of a property of the Veil model `mod`, whose
notations are replaced by what they stand for, writes
among the declarations `names` that the claim names, in the order in which it writes them.
Veil elaborates the text together with what it adds, so an identifier that `stx` does not
bind as a variable is looked up by its name. A field and a constructor are found also
when the claim names only their type. In a pattern or in braces, they are found by their last names among
those whose structure the claim builds or takes apart, or which it matches: Lean names the constructor
in the claim, or in the type of the function that it makes of the pattern.
-/
meta def writtenInModel (mod : Veil.Module) (names : Array Name) (stx : Syntax) : CommandElabM (Array Name) := do
  let env ← getEnv
  let types := names.foldl (fun types name => types.insert (typeOfPart env name)) ({} : NameSet)
  let allEnv := env.setExporting false
  let constructors := names.foldl (init := ({} : NameSet)) fun found name =>
    let inType := if isVeilAction env name then #[] else (allEnv.find? name).elim #[] (·.type.getUsedConstants)
    (inType.push name).foldl (fun found name => if allEnv.isConstructor name then found.insert name else found) found
  let partsOfTypes := constructors.toArray.flatMap fun constructor =>
    let type := typeOfPart allEnv constructor
    if types.contains type then
      ((getStructureInfo? env type).elim #[] (·.fieldNames)).map (type ++ ·) |>.push constructor
    else #[]
  let mut found := #[]
  for (stx, lookUp) in ← writtenIdents stx do
    let .ident _ _ written preresolved := stx | continue
    let parts := written.eraseMacroScopes.components.map toString
    let endingWith (names : Array Name) (parts : List String) := names.filter fun name => match name with
      | .str _ last => parts.contains last
      | _ => false
    let written ← match lookUp with
      | .inType => pure (endingWith names parts)
      | .inPattern => pure (endingWith partsOfTypes parts)
      | .variable => pure (endingWith names (parts.drop 1))
      | .declaration =>
        if let some part := modelPart? mod written then
          pure ((if names.contains part then #[part] else #[]) ++ endingWith names (parts.drop 1))
        else
          let resolved := (← resolveGlobalName written) ++ preresolved.filterMap fun
            | .decl name fields => some (name, fields)
            | _ => none
          let named := (resolved.map (·.1)).toArray.filter fun name => types.contains (typeOfPart env name)
          pure (named ++ endingWith names (if resolved.isEmpty then parts.drop 1 else resolved.flatMap (·.2)))
    for name in written do
      found := found.push (stx.getPos?, name)
  return inWrittenOrder found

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

/--
Fails unless the current namespace is that of the Veil model `mod`. Veil finds
the definitions of a model by their short names, so a namespace opened inside the
model could have others of the same names.
-/
meta def requireModelNamespace (mod : Veil.Module) (ref : Syntax) (what : String) : CommandElabM Unit := do
  unless (← getCurrNamespace) == mod.name do
    throwErrorAt ref "{what} is written directly in the Veil model {mod.name}, not in a namespace opened inside it"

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

/--
Whether the type `type` of a theorem is the proposition `proposition`, unfolding
only reducible definitions, such as `>` for `<`, and matchers, the functions that
Lean makes for `match`. So the proposition states what the theorem states, not
what it computes to. Lean may give the proposition another matcher than the
theorem for the same `match`, always when the theorem is imported, and no one
writes a matcher, so its name makes no difference.
-/
meta def isPropositionOf (type proposition : Expr) : MetaM Bool :=
  Meta.withReducible <| Meta.withCanUnfoldPred (fun config info => do
    if Meta.isMatcherCore (← getEnv) info.name then return true
    Meta.canUnfoldDefault config info) <| Meta.isDefEq type proposition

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

-- kukw: follows RequirementProofs.proof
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
  let expanded ← expandNotations (← `([tlfml| $formula]))
  let names := statedNames written mod.name ++ (← writtenParts mod expanded)
  let written ← writtenInModel mod names expanded
  let text ← writtenText formula
  modifyEnv fun env => specLinkExt.addEntry env (.criterion { link with
    decl, linked := .temporal #[proof, progress] conditions, text
    names := withPartsOfTypes env names written, written })

/-! ## The links -/

-- kukw: follows RequirementIds.link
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

-- kukw: end
/-- Whether the name written after `formalizes` is that of a term: one identifier, unless it has the form of the ID of a requirement. -/
meta def namesTerm (stx : Ident) : Bool :=
  stx.getId.isAtomic && (splitRequirementId? stx.getId.toString).isNone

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
      let (names, written) ← liftTermElabM do
        let (expected, written) ← withWritten do
          let expected ← Term.elabType proposition
          Term.synthesizeSyntheticMVarsNoPostponing
          return expected
        let expected ← instantiateMVars expected
        if expected.hasExprMVar then
          throwErrorAt proposition "the proposition has holes: state it in full, as theorem '{privateToUserName decl}' states it"
        let type ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels decl)
        unless ← isPropositionOf type expected do
          throwErrorAt proposition "theorem '{privateToUserName decl}' does not prove the proposition: it proves{indentExpr type}"
        return (statedNames expected, written)
      let text ← writtenText proposition
      modifyEnv fun env => specLinkExt.addEntry env (.criterion { link with
        decl, linked := .theorem, text, names := withPartsOfTypes env names written, written })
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
        throwErrorAt declStx "'{privateToUserName decl}' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and the declaration that represents a term of the glossary to the term, `formalizes <term> with <declaration>`"
      let text ← if modelProof.isSome then veilPropertyText? decl else veilDeclarationText? decl
      -- A property states a claim, and any other declaration of a model none.
      let env ← getEnv
      let claim? := if modelProof.isSome then (env.find? decl).bind (·.value?) else none
      let property? := (← currentModel?).bind fun mod =>
        (mod.assertions.find? (mod.name ++ ·.name == decl)).map fun property => (mod, property.term)
      let property? ← property?.mapM fun (mod, term) => return (mod, ← expandNotations term)
      let parts ← property?.elim (pure #[]) fun (mod, term) => writtenParts mod term
      let names := claim?.elim #[] fun claim => statedNames claim decl.getPrefix ++ parts
      let written ← property?.elim (pure #[]) fun (mod, term) => writtenInModel mod names term
      modifyEnv fun env => specLinkExt.addEntry env (.criterion { link with
        decl, linked := modelProof.elim .modelDeclaration .property, text
        names := withPartsOfTypes env names written, written })

end Kukw

end
