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
model, or, with `as` and the proposition that it proves, a theorem. Other
declarations of a Veil model, such as its actions, may also be linked inside
the model, as far as the verification level of the criterion allows;
`kukw check-links` checks it.

With the reference name of a term of the glossary, links to the term the
declarations that carry its meaning, such as definitions, but no theorem, and no
property or trusted invariant of a Veil model.

```lean
formalizes CORE_001.one_leader with single_leader, unique_ids
formalizes CORE_002.next_is_greater as ∀ n, n < next n with lt_next
formalizes next_number with next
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
Whether `decl` is a property or a trusted invariant of a Veil model: of the one
that is being elaborated, or of another one, as `veilPropertyModel?` finds it.
-/
meta def isVeilClaim (decl : Name) : CommandElabM Bool := do
  if let some mod := (Veil.localEnv.getState (← getEnv)).currentModule then
    if mod.assertions.any fun a =>
        (a.kind matches .invariant | .safety | .trustedInvariant) && mod.name ++ a.name == decl then
      return true
  return (veilPropertyModel? (← getEnv) decl).isSome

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
meta def elabTermLink (termStx : Ident) (proposition? : Option Term) (declStxs : Array Ident) :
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

-- kukw: implements REQ_002, TRACE_001, TRACE_002, TRACE_006, VIEW_001; follows RequirementIds.link
@[command_elab formalizesCmd, inherit_doc formalizesCmd]
meta def elabFormalizes : CommandElab := fun stx => do
  let criterionStx : Ident := ⟨stx[1]⟩
  let proposition? : Option Term := if stx[2].getNumArgs == 0 then none else some ⟨stx[2][1]⟩
  let declStxs : Array Ident := stx[4].getSepArgs.map (⟨·⟩)
  -- One identifier is a term, unless it has the form of the ID of a requirement.
  if criterionStx.getId.isAtomic && (splitRequirementId? criterionStx.getId.toString).isNone then
    elabTermLink criterionStx proposition? declStxs
    return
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
      unless ← isTheorem decl do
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
      unless modelProof.isSome || (← isVeilModelDeclaration decl) do
        if let some model := veilPropertyModel? (← getEnv) decl then
          throwErrorAt declStx "'{privateToUserName decl}' is declared in Veil model {privateToUserName model}: link it to a criterion inside the model"
        throwErrorAt declStx "'{privateToUserName decl}' is neither a theorem nor a declaration of the Veil model in which it is linked: link a declaration of a Veil model inside the model, and a definition to a term of the glossary, `formalizes <term> with {privateToUserName decl}`"
      let text ← if modelProof.isSome then veilPropertyText? decl else veilDeclarationText? decl
      modifyEnv (traceLinkExt.addEntry · { link with decl, modelProof, text })

end Kukw

end
