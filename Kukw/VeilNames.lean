module

public import Lean
public import Kukw.VeilModel
public import Kukw.VeilNames.Data
public meta import Kukw.VeilModel
public meta import Kukw.VeilNames.Data
public meta import Veil

/-!
# The names of a Veil model

Veil binds variables around what the source of a model writes, such as `st` and one for
each component of the state. So a variable of the source that has the name of a component
of the state, of a parameter of the model or of a variable that Veil binds can hide it,
or be hidden by it. `forbiddenHere` reports every such variable of a command of Veil,
whether or not one hides the other: this is simple to state, and another name is easy to
give.

In a command of Lean, such as a `def`, a variable may have such a name, because the
model binds nothing there. When a `def` uses a ghost relation without its state, what
Lean takes for the state is found by `Kukw.VeilState`.

`veilNamesLinter` looks at this after each command inside a Veil model. Lean runs no
linter for a command that quotes `#guard_msgs` inside it, so the names in such a command
are left to review.

The variables that Veil binds around the source are the data of `Kukw.VeilNames.Data`. It
is recorded from a model that uses no such name itself, in `KukwTest.VeilNames`, which
checks that the data is up to date, such as after an upgrade of Veil.
-/

public meta section

namespace Kukw.VeilNames

open Lean Elab Command

-- kukw: implements TRACE_001.variable_names, TRACE_001.component_names
/--
The names of the variables that the source binds in the commands of Veil in `tree`,
except in proofs and where `isElsewhere` holds for the position of the binder. `inVeil`
is whether `tree` is part of such a command, also of one that a macro has written. The
statement of a proof is Veil's or one of the model, so the names in a proof cannot
change what a model says.

Two binders have no name of the source at their position: the tactic `rename` tells Lean
of none, and a `have` without a name binds `this`, at a position that Lean marks as
canonical, unlike that of a variable that it binds again, such as in a `match`.
-/
partial def boundNames (tree : InfoTree) (isElsewhere : String.Pos.Raw → Bool) (inVeil : Bool) (found : NameSet := {}) : NameSet :=
  let below (inVeil : Bool) (children : PersistentArray InfoTree) (found : NameSet) :=
    children.foldl (fun found tree => boundNames tree isElsewhere inVeil found) found
  let bind (name : Name) (pos : String.Pos.Raw) := if !inVeil || isElsewhere pos then found else found.insert name
  match tree with
  | .context _ tree => boundNames tree isElsewhere inVeil found
  | .hole _ => found
  | .node (.ofCommandInfo { stx, .. }) children =>
    if [``Veil.proveTemporalBy, ``Veil.proveVeilInvariantGoal, `Kukw.proveProgressBy].any stx.isOfKind then found
    else below (inVeil || stx.getKind.getRoot == `Veil || stx.isOfKind `Kukw.formalizesFormulaCmd) children found
  | .node info children => below inVeil children <| match info with
    | .ofTermInfo { stx := .ident (.original _ pos _ _) _ name _, expr := .fvar _, isBinder := true, .. } => bind name pos
    | .ofTermInfo { stx := .ident (.synthetic pos _ true) _ name _, expr := .fvar _, isBinder := true, .. } =>
      if name.hasMacroScopes then found else bind name pos
    | .ofTacticInfo { stx, .. } => match stx.isOfKind ``Parser.Tactic.rename, stx.getArgs.back? with
      | true, some (.ident (.original _ pos _ _) _ name _) => bind name pos
      | _, _ => found
    | _ => found

/--
The names of the variables that Veil binds for the component `component` of the
state, besides its own. For `leader`, they are `__veil_leader` and `leader_conc`,
from which it puts the state together for a ghost relation, and in a `transition`
`leaderconc` and, for the next state, `leader'` and `leaderconc'`. All but the first
are for a component that can change.
-/
def namesFor (component : Veil.StateComponent) (inTransition : Bool) : List Name :=
  let mutable (suffixes : List String) :=
    if component.mutability matches .immutable then [] else suffixes.map component.name.appendAfter
  if inTransition then mutable ["conc", "'", "conc'"]
  else Veil.mkVeilImplementationDetailName component.name :: mutable ["_conc"]

/-- The names of the variables that Veil binds for the components of the state of `mod`. -/
def componentNames (mod : Veil.Module) : NameSet :=
  .ofList <| mod.signature.toList.flatMap fun component =>
    component.name :: namesFor component false ++ namesFor component true

/--
What has the name `name` in the Veil model `mod`, if a variable of the source must not
have it: a component of the state, a parameter of the model, or a variable that Veil
binds around what the source writes.
-/
def forbidden? (mod : Veil.Module) (name : Name) : Option String :=
  if mod.signature.any (·.name == name) then some "a component of the state"
  else if mod.parameters.any (·.name == name) then some "a parameter of the model"
  else if (componentNames mod).contains name || veilVariables.contains name || "__veil_".isPrefixOf name.toString then
    some "a variable that Veil binds"
  else none

/--
The names of the variables that the command `stx` binds, as far as it has been
elaborated, for which `forbidden?` gives something, with this. This is for the commands
of Veil. Lean binds the components and the parameters of the model, and what
a `variable` declares, again in later commands, at the position of their declaration,
which does not count.
-/
def forbiddenHere (mod : Veil.Module) (stx : Syntax) : CommandElabM (List (Name × String)) := do
  let contains (stx : Syntax) (pos : String.Pos.Raw) := stx.getPos?.any (· ≤ pos) && stx.getTailPos?.any (pos < ·)
  let declared := mod.signature.map (·.userSyntax) ++ mod.parameters.map (·.userSyntax)
  let isElsewhere (pos : String.Pos.Raw) := !contains stx pos || declared.any (contains · pos)
  let bound := (← getInfoTrees).foldl (fun found tree => boundNames tree isElsewhere false found) {}
  return bound.toList.filterMap fun name => (forbidden? mod name).map (name, ·)

/--
A component of the state and another component or a parameter of the model that has
one of its `namesFor`, if there are such. Veil binds this name, and the other one is
not seen where it does: with a component `leader` that can change, a `transition`
gives a ghost relation the next leader for a component `leader'`. This looks at the
model only, because no command has to be there: Veil makes the state without
`#gen_state` too.
-/
def clash? (mod : Veil.Module) : Option (Name × Name) :=
  let names := mod.signature.map (·.name) ++ mod.parameters.map (·.name)
  let hasTransition := mod.procedures.any (·.info matches .action _ (definedViaTransition := true))
  mod.signature.findSome? fun component =>
    let bound := namesFor component false ++ if hasTransition then namesFor component true else []
    (bound.find? names.contains).map (component.name, ·)

/-- What is wrong with the names of the Veil model `mod` that `clash?` finds, if there are such. -/
def problem? (mod : Veil.Module) : Option MessageData :=
  (clash? mod).map fun (component, name) =>
    m!"in the model {mod.name}, Veil binds '{name}' for the component '{component}' of the state, so that the component or the parameter '{name}' of the model is not always seen: give one of the two another name"

/--
Reports, after a command inside a Veil model, each variable that has the name of
something of the model or of Veil, and, at `#gen_spec`, names of the model that clash.
-/
def veilNamesLinter : Linter where
  run stx := do
    let some mod ← currentModel? | return
    for (name, what) in ← forbiddenHere mod stx do
      logErrorAt stx m!"in the model {mod.name}, '{name}' is the name of {what}, so a variable of that name may mean something else than it seems to: give the variable another name"
    if (stx.find? (·.isOfKind ``Veil.genSpec)).isSome then
      if let some problem := problem? mod then logErrorAt stx problem

initialize addLinter veilNamesLinter

end Kukw.VeilNames

end
