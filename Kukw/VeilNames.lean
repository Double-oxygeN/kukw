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
  hides the other: this is simple to state, and another name is easy to give. In a
  command of Lean, such as a `def`, a variable may have such a name. But when the `def`
  uses a ghost relation without giving it the state, Veil writes the names of the
  components there, and Lean reads them as something of the `def`, which `misreadHere`
  finds.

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
  /-- A variable: whether it is applied to arguments, whether it is a type, and whether Veil or the model binds it, as far as Lean tells. -/
  | variable (applied isType ofModel : Bool)
  deriving BEq, Inhabited

/-- What kind of command a part of the source belongs to. -/
inductive Place where
  /-- A command of Lean, such as a `def`, in which Veil binds nothing of the model. -/
  | lean
  /-- A command of Veil, also one that a macro has written. -/
  | veil
  /-- A proof. Its statement is Veil's, or one of the model, so the names in it cannot change what a model says. -/
  | proof
  deriving BEq, Inhabited

/-- What the part of the source below `info` belongs to, when `info` itself is in `place`. -/
def Place.below (place : Place) (info : Info) : Place :=
  match info with
  | .ofCommandInfo { stx, .. } =>
    if place == .proof || [``Veil.proveTemporalBy, ``Veil.proveVeilInvariantGoal, `Kukw.proveProgressBy].any stx.isOfKind then .proof
    else if place == .veil || stx.getKind.getRoot == `Veil || stx.isOfKind `Kukw.formalizesFormulaCmd then .veil
    else .lean
  | _ => place

/-- An identifier that a command wrote. -/
structure Written where
  /-- The identifier. -/
  name : Name
  /-- What Lean read it as. -/
  reading : Reading
  /-- Where it is. -/
  place : Place := .veil
  deriving BEq, Inhabited

/-- Whether `stx` applies the identifier `name` to arguments, also as `@name`. -/
def appliesTo (stx : Syntax) (name : Name) : Bool :=
  stx.isOfKind ``Parser.Term.app &&
    let head := if stx[0].isOfKind ``Parser.Term.explicit then stx[0][1] else stx[0]
    head.isIdent && head.getId == name

/-- What the information of Lean tells of the variables of a command. -/
structure Binders where
  /-- The names of the variables that the source binds in a command of Veil, each with the positions of their binders. -/
  ofSource : NameMap (List String.Pos.Raw) := {}
  /-- The variables that Veil binds, or that Lean binds again where the model declares a component or a parameter. -/
  ofModel : FVarIdSet := {}

/--
What `tree`, which is in `place`, tells of the variables that are bound in it, added to
`found`. `isDeclared` holds for the positions in the declarations of the components and
the parameters of the model, where Lean binds these again in later commands. Two
binders have no name of the source at their position: the tactic `rename` tells Lean of
none, and a `have` without a name binds `this`. Lean marks the position of `this` as
canonical, unlike that of a variable that it binds again, such as in a `match`.
-/
partial def bindersOf (tree : InfoTree) (isDeclared : String.Pos.Raw → Bool) (place : Place) (found : Binders := {}) : Binders :=
  let bind (found : Binders) (name : Name) (pos : String.Pos.Raw) : Binders :=
    if place != .veil then found
    else { found with ofSource := found.ofSource.insert name (pos :: (found.ofSource.find? name).getD []) }
  match tree with
  | .context _ tree => bindersOf tree isDeclared place found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofTermInfo { stx := .ident source _ name _, expr := .fvar id, isBinder := true, .. } =>
        match source with
        | .original _ pos _ _ => if isDeclared pos then { found with ofModel := found.ofModel.insert id } else bind found name pos
        | .none => { found with ofModel := found.ofModel.insert id }
        | .synthetic pos _ canonical => if canonical && !name.hasMacroScopes then bind found name pos else found
      | .ofTacticInfo { stx, .. } =>
        match stx.isOfKind ``Parser.Tactic.rename, stx.getArgs.back? with
        | true, some (.ident (.original _ pos _ _) _ name _) => bind found name pos
        | _, _ => found
      | _ => found
    children.foldl (fun found tree => bindersOf tree isDeclared (place.below info) found) found

/--
The identifiers in `tree`, which is in `place`, that no position in the source has, so
that a command wrote them. An identifier with macro scopes cannot be read as something
of the user, and one that declares something is not read. `parent` is the enclosing
term, and `binders` is what `bindersOf` tells. An identifier `name` that was read as a
constant `constant` for which `isHarmless place name constant` holds is left out.
`mctx` gives the types that Lean has found for them.
-/
partial def writtenIdentifiers (tree : InfoTree) (binders : Binders) (isHarmless : Place → Name → Name → Bool)
    (place : Place) (found : Array Written := #[]) (parent : Syntax := .missing) (mctx : MetavarContext := {}) : Array Written :=
  match tree with
  | .context (.commandCtx { mctx, .. }) tree => writtenIdentifiers tree binders isHarmless place found parent mctx
  | .context _ tree => writtenIdentifiers tree binders isHarmless place found parent mctx
  | .hole _ => found
  | .node info children =>
    let (found, parent) := match info with
      | .ofTermInfo { stx, expr, isBinder, lctx, .. } =>
        match stx with
        | .ident source _ name _ =>
          if isBinder || name.hasMacroScopes || source matches .original .. then (found, stx)
          else match expr.getAppFn.consumeMData with
            | .const constant _ =>
              if isHarmless place name constant then (found, stx)
              else (found.push { name, place, reading := .constant constant }, stx)
            | .fvar id =>
              let isType := (lctx.find? id).any fun variable_ =>
                (instantiateMVarsCore mctx variable_.type).1.cleanupAnnotations.isSort
              (found.push { name, place, reading := .variable (appliesTo parent name) isType (binders.ofModel.contains id) }, stx)
            | _ => (found, stx)
        | _ => (found, stx)
      | _ => (found, parent)
    children.foldl (fun found tree => writtenIdentifiers tree binders isHarmless (place.below info) found parent mctx) found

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
  | .variable applied isType _ =>
    (data.meanings.contains name && (applied || (!isType && name.toString.toList.head?.any (·.isUpper)))) ||
      (name.isAtomic && !isType && (name == model.getRoot || data.namespaces.contains name))

/-- What `bindersOf` tells of the current command, as far as it has been elaborated, which is in `place`. -/
def bindersHere (mod : Veil.Module) (place : Place) : CommandElabM Binders := do
  let declared := mod.signature.map (·.userSyntax) ++ mod.parameters.map (·.userSyntax)
  let isDeclared (pos : String.Pos.Raw) := declared.any fun declaration =>
    declaration.getPos?.any (· ≤ pos) && declaration.getTailPos?.any (pos < ·)
  return (← getInfoTrees).foldl (fun found tree => bindersOf tree isDeclared place found) {}

/--
The names in the current command, as far as it has been elaborated, that Veil wrote and
that Lean read as something else than what Veil means by them, each with what it was
read as. `place` is what Lean has not told yet about a command that is not done.

Two more names than those of `Written.isMisread` are misread, outside of proofs. In a
command of Lean, it is the name of a component, or of a parameter that is no type,
whatever it was read as, unless Veil has bound it there itself: the model binds none in
such a command. In a command of Veil, it is a name that `forbidden?` tells, when it was
read as a variable that the source has bound before the command, with `variable`. One
that it has bound in the command is found by `forbiddenHere`.
-/
def misreadHere (mod : Veil.Module) (place : Place := .lean) : CommandElabM (Array Written) := do
  let env ← getEnv
  let modules ← veilModules env
  let binders ← bindersHere mod place
  let values := mod.signature.map (·.name) ++ (mod.parameters.filter fun p => !(p.kind matches .sort _)).map (·.name)
  let isHarmless (place : Place) (name constant : Name) :=
    !(place == .lean && values.contains name) && name.isSuffixOf constant &&
      (env.getModuleIdxFor? constant).any (modules.contains ·.toNat)
  let written := (← getInfoTrees).foldl (fun found tree => writtenIdentifiers tree binders isHarmless place found) #[]
  return written.filter fun written => written.isMisread env modules mod.name data || match written.place, written.reading with
    | .lean, .variable _ _ ofModel => !ofModel && (forbidden? mod written.name).isSome && !(mod.parameters.any fun p => p.name == written.name && p.kind matches .sort _)
    | .lean, .constant _ => values.contains written.name
    | .veil, .variable _ _ ofModel => !ofModel && binders.ofSource.contains written.name && (forbidden? mod written.name).isSome
    | _, _ => false

/--
The names of the variables that the command `stx`, which is in `place`, binds, as far as
it has been elaborated, for which `forbidden?` gives something, with this. This is for
the commands of Veil. A variable that a `variable` before the command binds is not one
of it.
-/
def forbiddenHere (mod : Veil.Module) (stx : Syntax) (place : Place := .lean) : CommandElabM (List (Name × String)) := do
  let isHere (pos : String.Pos.Raw) := stx.getPos?.any (· ≤ pos) && stx.getTailPos?.any (pos < ·)
  return (← bindersHere mod place).ofSource.toList.filterMap fun (name, positions) =>
    if positions.any isHere then (forbidden? mod name).map (name, ·) else none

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
  if let some written := (← misreadHere mod .veil)[0]? then return some written.name
  if let some (name, _) := (← forbiddenHere mod (← getRef) .veil).head? then return some name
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
    for { name, reading, .. } in ← misreadHere mod do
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
