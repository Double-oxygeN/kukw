module

public import Lean
public import Kukw.VeilModel
public import Kukw.VeilNames.Data
public meta import Kukw.VeilModel
public meta import Kukw.VeilNames.Data
public meta import Veil

/-!
# The names of a Veil model

Veil writes the definitions and the statements of a model as text, with plain
identifiers such as `And`, `VeilM.assume` or `Option.some`, and Lean reads them in
the namespace of the model and among its variables. In the same way, it binds
variables around what the source writes, such as `st` and one for each component of
the state. So a name can mean something else than it seems to, in two ways:

- A declaration or a variable of the model takes the place of a constant that Veil
  means. Lean records for every identifier what it was read as, and `misreadHere` looks
  at every identifier that Veil wrote.
- A variable of the source has the name of a component of the state, of a parameter of
  the model or of a variable that Veil binds, so that one can hide the other.
  `forbiddenHere` reports every such variable of a command of Veil, whether or not one
  hides the other: this is simple to state, and another name is easy to give.

In a command of Lean, such as a `def`, a variable may have such a name, because the
model binds nothing there. When a `def` uses a ghost relation without its state, what
Lean takes for the state is found by `Kukw.VeilState`.

`veilNamesLinter` looks at this after each command inside a Veil model. Lean runs no
linter for a command that quotes `#guard_msgs` inside it, so the names in such a command
are left to review.

What Veil means by a name of one component, such as `And`, and the variables that it
binds around the source, are the data of `Kukw.VeilNames.Data`. It is recorded from a
model that uses no such name itself, in `KukwTest.VeilNames`, which checks that the data
is up to date, such as after an upgrade of Veil. A name of several components says
itself what Veil means by it.
-/

public meta section

namespace Kukw.VeilNames

open Lean Elab Command

/-- What an identifier was read as. -/
inductive Reading where
  /-- A constant. -/
  | constant (name : Name)
  /-- A variable: whether it is applied to arguments, and whether it is a type. -/
  | variable (applied isType : Bool)
  deriving BEq, Inhabited

/-- An identifier that a command wrote. -/
structure Written where
  /-- The identifier. -/
  name : Name
  /-- What Lean read it as. -/
  reading : Reading
  deriving BEq, Inhabited

/-- Whether `stx` applies the identifier `name` to arguments, also as `@name`. -/
def appliesTo (stx : Syntax) (name : Name) : Bool :=
  stx.isOfKind ``Parser.Term.app &&
    let head := if stx[0].isOfKind ``Parser.Term.explicit then stx[0][1] else stx[0]
    head.isIdent && head.getId == name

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
The identifiers in `tree` that no position in the source has, so that a command
wrote them. An identifier with macro scopes cannot be read as something of the user,
and one that declares something is not read. `parent` is the enclosing term. An
identifier `name` that was read as a constant `constant` for which
`isHarmless name constant` holds is left out. `mctx` gives the types that Lean has found
for them.
-/
partial def writtenIdentifiers (tree : InfoTree) (isHarmless : Name → Name → Bool) (found : Array Written := #[])
    (parent : Syntax := .missing) (mctx : MetavarContext := {}) : Array Written :=
  match tree with
  | .context (.commandCtx { mctx, .. }) tree => writtenIdentifiers tree isHarmless found parent mctx
  | .context _ tree => writtenIdentifiers tree isHarmless found parent mctx
  | .hole _ => found
  | .node info children =>
    let (found, parent) := match info with
      | .ofTermInfo { stx, expr, isBinder, lctx, .. } =>
        match stx with
        | .ident source _ name _ =>
          if isBinder || name.hasMacroScopes || source matches .original .. then (found, stx)
          else match expr.getAppFn.consumeMData with
            | .const constant _ =>
              if isHarmless name constant then (found, stx)
              else (found.push { name, reading := .constant constant }, stx)
            | .fvar id =>
              let isType := (lctx.find? id).any fun variable_ =>
                (instantiateMVarsCore mctx variable_.type).1.cleanupAnnotations.isSort
              (found.push { name, reading := .variable (appliesTo parent name) isType }, stx)
            | _ => (found, stx)
        | _ => (found, stx)
      | _ => (found, parent)
    children.foldl (fun found tree => writtenIdentifiers tree isHarmless found parent mctx) found

/-- What is known of the names that Veil writes. -/
structure Data where
  /-- What Veil means by each name. -/
  meanings : NameMap (List Name)
  /-- The first components of the names that have several. -/
  namespaces : NameSet

/-- The data of the list `names`. -/
def Data.of (names : List (Name × List Name)) : Data where
  meanings := .ofList names _
  namespaces := names.foldl (fun set (name, _) => if name.isAtomic then set else set.insert name.getRoot) {}

/-- The data of `Kukw.VeilNames.Data`. -/
def data : Data := .of veilNames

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

/-- Whether the constant `constant` is what `meant` is defined as, such as `PUnit.unit` for `Unit.unit`, for which Lean may take it. -/
def isDefinitionOf (env : Environment) (constant meant : Name) : Bool :=
  ((env.find? meant).bind (·.value?)).any (·.getLambdaBody.getAppFn.isConstOf constant)

/-- The indices of the modules of Veil in `env`, and of those that they import, such as Lean's. -/
def computeVeilModules (env : Environment) : Std.HashSet Nat := Id.run do
  let mut found : Std.HashSet Nat := {}
  let mut pending := (env.header.moduleNames.filter (·.getRoot == `Veil)).filterMap env.getModuleIdx?
  while !pending.isEmpty do
    let idx := pending.back!
    pending := pending.pop
    if found.contains idx.toNat then continue
    found := found.insert idx.toNat
    if let some data := env.header.moduleData[idx.toNat]? then
      pending := pending ++ data.imports.filterMap fun imported => env.getModuleIdx? imported.module
  return found

/-- What `veilModules` has computed, with the names of the modules that it was computed for. -/
initialize veilModulesRef : IO.Ref (Option (UInt64 × Std.HashSet Nat)) ← IO.mkRef none

/-- The result of `computeVeilModules`, which is computed once for the imports of a file. -/
def veilModules (env : Environment) : BaseIO (Std.HashSet Nat) := do
  let key := hash env.header.moduleNames
  if let some (known, modules) := ← veilModulesRef.get then
    if known == key then return modules
  let modules := computeVeilModules env
  veilModulesRef.set (some (key, modules))
  return modules

/--
Whether Lean read an identifier of the Veil model `model` as something else than
what Veil means by it.

What Veil means by a name of several components follows from the name: the constant
of this name, below `Veil` or not, or the one of the model that has it as its full
name. For a name of one component, the data tells it, because Veil writes the
names that the user has chosen in the same way.

A constant of Veil or of Lean whose name ends in what Veil wrote is never one of the
user: it is what a tactic means by the name of one of its options, for example.

Such a name can be the one of a variable of the user, such as a parameter `id` of
an action, which Veil passes on as an argument. So a variable takes the place of a
function only where it is applied. It takes the place of a type or a proposition,
such as `False`, whose name starts with a capital letter, and of the first
component of a longer name, such as `Option` of `Option.some`, or of the name of the
model, with which the names of what Veil makes for it start, anywhere, unless it is a
type itself.
-/
def Written.isMisread (env : Environment) (veilModules : Std.HashSet Nat) (model : Name) (written : Written)
    (data : Data) : Bool :=
  let isOfVeil (constant : Name) := (env.getModuleIdxFor? constant).any (veilModules.contains ·.toNat)
  let { name, reading, .. } := written
  match reading with
  | .constant constant =>
    let meant := (data.meanings.find? name).getD []
    if meant.contains constant || meant.any (isDefinitionOf env constant) then false
    else if name.isSuffixOf constant && isOfVeil constant then false
    else if name.isAtomic then !meant.isEmpty
    else if model.isPrefixOf name && env.contains name then constant != name
    else !meant.isEmpty || isOfVeil name || isOfVeil (`Veil ++ name)
  | .variable applied isType =>
    (data.meanings.contains name && (applied || (!isType && name.toString.toList.head?.any (·.isUpper)))) ||
      (name.isAtomic && !isType && (name == model.getRoot || data.namespaces.contains name))

/-- The names in the current command, as far as it has been elaborated, that Veil wrote and that Lean read as something else than what Veil means by them, each with what it was read as. -/
def misreadHere (mod : Veil.Module) : CommandElabM (Array Written) := do
  let env ← getEnv
  let modules ← veilModules env
  let isHarmless (name constant : Name) :=
    name.isSuffixOf constant && (env.getModuleIdxFor? constant).any (modules.contains ·.toNat)
  let written := (← getInfoTrees).foldl (fun found tree => writtenIdentifiers tree isHarmless found) #[]
  return written.filter (·.isMisread env modules mod.name data)

/--
The names of the variables that the command `stx` binds, as far as it has been
elaborated, for which `forbidden?` gives something, with this. This is for the commands
of Veil. `inVeil` is set when `stx` is one that is not done, of which Lean does not tell
this yet. Lean binds the components and the parameters of the model, and what
a `variable` declares, again in later commands, at the position of their declaration,
which does not count.
-/
def forbiddenHere (mod : Veil.Module) (stx : Syntax) (inVeil := false) : CommandElabM (List (Name × String)) := do
  let contains (stx : Syntax) (pos : String.Pos.Raw) := stx.getPos?.any (· ≤ pos) && stx.getTailPos?.any (pos < ·)
  let declared := mod.signature.map (·.userSyntax) ++ mod.parameters.map (·.userSyntax)
  let isElsewhere (pos : String.Pos.Raw) := !contains stx pos || declared.any (contains · pos)
  let bound := (← getInfoTrees).foldl (fun found tree => boundNames tree isElsewhere inVeil found) {}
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

/--
A name of the Veil model `mod` that may mean something else than it seems to, as
`veilNamesLinter` has found it in the source that is being elaborated. What the current
command has read itself and what `clash?` finds count too.
-/
def problem? (mod : Veil.Module) : CommandElabM (Option Name) := do
  if let some written := (← misreadHere mod)[0]? then return some written.name
  if let some (name, _) := (← forbiddenHere mod (← getRef) (inVeil := true)).head? then return some name
  if let some (_, name) := clash? mod then return some name
  return (← findingsBefore mod).findSome? fun found => match found.what with
    | .name name => some name
    | _ => none

-- kukw: implements TRACE_001
/--
Reports, after a command inside a Veil model, each variable that has the name of
something of the model or of Veil, each name that Veil wrote and that Lean read as
something else than what Veil means by it, and, at `#gen_spec`, names of the model that
clash.
-/
def veilNamesLinter : Linter where
  run stx := do
    let some mod ← currentModel? | return
    let mut reported : NameSet := {}
    for (name, what) in ← forbiddenHere mod stx do
      reported := reported.insert name
      keepFinding mod stx (.name name)
      logErrorAt stx m!"in the model {mod.name}, '{name}' is the name of {what}, so a variable of that name may mean something else than it seems to: give the variable another name"
    if (stx.find? (·.isOfKind ``Veil.genSpec)).isSome then
      if let some (component, name) := clash? mod then
        reported := reported.insert name
        logErrorAt stx m!"in the model {mod.name}, Veil binds '{name}' for the component '{component}' of the state, so that the component or the parameter '{name}' of the model is not always seen: give one of the two another name"
    for { name, reading } in ← misreadHere mod do
      if reported.contains name then continue
      reported := reported.insert name
      keepFinding mod stx (.name name)
      let other := match reading with
        | .constant constant => s!"'{privateToUserName constant}'"
        | _ => "a variable of that name"
      logErrorAt stx m!"Veil writes the name '{name}' into the model {mod.name}, and Lean reads {other} in its place, so that the model says something else than it seems to: give it another name"

initialize addLinter veilNamesLinter

end Kukw.VeilNames

end
