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
actions of a Veil model, may also be linked to a requirement that is not to be
proved.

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

-- kukw: implements TRACE_002
/--
When `decl` is a property of a Veil model other than the one that is being
elaborated, such as after `end` of its model, the model. A property is found
from the conjunction of the properties of its model, which `#gen_spec` declares,
so a property linked outside its model before `#gen_spec` is not found, and a
`trusted invariant`, which is in the conjunction too, is found as well.
-/
meta def veilModelOutside? (decl : Name) : CommandElabM (Option Name) := do
  let model := decl.getPrefix
  if let some mod := (Veil.localEnv.getState (← getEnv)).currentModule then
    if mod.name == model then return none
  let some value := ((← getEnv).find? (model ++ Veil.assembledInvariantsName)).bind (·.value?)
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

-- kukw: implements REQ_002, TRACE_001, TRACE_002; follows RequirementIds.link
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
      modifyEnv (traceLinkExt.addEntry · { link with decl, hasProposition := true })
    else
      throwErrorAt stx[4] "a link with `as` names one theorem, which proves the proposition: write one link for each proposition"
  | none =>
    for declStx in declStxs do
      let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo declStx
      if ← isTheoremLike decl then
        throwErrorAt declStx "state the proposition that theorem '{privateToUserName decl}' proves: `formalizes {criterion} as <proposition> with {privateToUserName decl}`"
      let modelProof ← veilModelProof? decl
      let outsideModel ← if modelProof.isNone then veilModelOutside? decl else pure none
      modifyEnv (traceLinkExt.addEntry · { link with decl, modelProof, outsideModel })

end Kukw

end
