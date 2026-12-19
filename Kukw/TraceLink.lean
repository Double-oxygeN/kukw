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

The proof of a property is every theorem that `#gen_theorems` adds for the
verification conditions of its model, since each of them assumes all the
properties and invariants of the model. The link records them, so that
`kukw check-axioms` checks them.

A link to a theorem proved by hand states, with `as`, the proposition that the
theorem proves, and Lean checks it, unfolding only reducible definitions, such
as `>` for `<`, so that the proposition says what the theorem says:

```lean
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
```

Lean resolves the criterion, the declarations and the proposition when the
spec is built, so a link to a criterion or a declaration that does not exist,
or to a theorem that does not prove the proposition, is an error. A `module`
file that uses the command imports this module with `public import`. The links
are read with `traceLinks` of `Kukw.TraceLink.Basic`.
-/

public section

namespace Kukw

open Lean Elab Command

/--
Links declarations of a spec to the acceptance criterion `<ID>.<name>` of a
requirement that they formalize: the properties of a Veil model, or, with `as`
and the proposition that it proves, a theorem. Other declarations, such as the
actions of a Veil model, may also be linked, as far as the verification level
of the criterion allows; `kukw check-links` checks it.

```lean
formalizes CORE_001.one_leader with single_leader, unique_ids
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
```
-/
syntax (name := formalizesCmd) "formalizes " ident (&" as " term)? " with " ident,+ : command

-- kukw: implements TRACE_002; follows RequirementProofs.proof
/--
When `decl` is a property of the Veil model that is being elaborated, the
theorems of the verification conditions of the model: every verification
condition that Veil generates, except the alternatives that it does not prove.
They exist once `#gen_theorems` has run.
-/
meta def veilModelProof? (decl : Name) : CommandElabM (Option (Array Name)) := do
  let some mod := (Veil.localEnv.getState (← getEnv)).currentModule
    | return none
  let isProperty := mod.assertions.any fun assertion =>
    (assertion.kind matches .invariant | .safety) && mod.name ++ assertion.name == decl
  unless isProperty do
    return none
  let some mgr ← (some <$> Veil.Verifier.readVCManager) <|> pure none
    | return some #[]
  let theorems := (mgr.vcIdsInDependencyOrder fun _ => true).filterMap fun vcId => do
    let vc ← mgr.nodes[vcId]?
    let .induction metadata := vc.metadata | none
    if metadata.kind matches .alternative then none else some (mod.name ++ vc.name)
  return some theorems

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

-- kukw: implements TRACE_003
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

-- kukw: implements TRACE_003
/--
When `decl` is a property or a trusted invariant of a Veil model other than the
one that is being elaborated, such as after `end` of its model, the model, as
`veilPropertyModel?` finds it. One linked outside its model before `#gen_spec`
is not found.
-/
meta def veilModelOutside? (decl : Name) : CommandElabM (Option Name) := do
  if let some mod := (Veil.localEnv.getState (← getEnv)).currentModule then
    if mod.name == decl.getPrefix then return none
  return veilPropertyModel? (← getEnv) decl

-- kukw: implements TRACE_001
/--
Whether the declaration `decl` is a theorem. A theorem of an imported module
whose proof is not exported is seen as an axiom while elaborating; it is taken
as a theorem here, and `kukw check-axioms`, which reads the modules with their
proofs, finds an imported axiom that is not one.
-/
meta def isTheoremLike (decl : Name) : CommandElabM Bool := do
  let env ← getEnv
  match env.find? decl with
  | some (.thmInfo _) => return true
  | some (.axiomInfo _) => return (env.getModuleIdxFor? decl).isSome
  | _ => return false

-- kukw: implements REQ_002, TRACE_001, TRACE_002, TRACE_003, VIEW_001; follows RequirementIds.link
@[command_elab formalizesCmd, inherit_doc formalizesCmd]
meta def elabFormalizes : CommandElab := fun stx => do
  let criterionStx : Ident := ⟨stx[1]⟩
  let proposition? : Option Term := if stx[2].getNumArgs == 0 then none else some ⟨stx[2][1]⟩
  let declStxs : Array Ident := stx[4].getSepArgs.map (⟨·⟩)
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
  let link : TraceLink := { requirementId := entry.requirementId, criterion, decl := .anonymous }
  match proposition? with
  | some proposition =>
    if h : declStxs.size = 1 then
      let declStx := declStxs[0]
      let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
      unless ← isTheoremLike decl do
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
      if ← isTheoremLike decl then
        throwErrorAt declStx "state the proposition that theorem '{privateToUserName decl}' proves: `formalizes {criterion} as <proposition> with {privateToUserName decl}`"
      let modelProof ← veilModelProof? decl
      let outsideModel ← if modelProof.isNone then veilModelOutside? decl else pure none
      let inModel ← isVeilModelDeclaration decl
      let text ← if modelProof.isSome then veilPropertyText? decl else veilDeclarationText? decl
      modifyEnv (traceLinkExt.addEntry · { link with decl, modelProof, outsideModel, inModel, text })

end Kukw

end
