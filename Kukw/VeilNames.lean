module

public import Lean
public import Kukw.VeilNames.Data
public meta import Kukw.VeilNames.Data
public meta import Veil

/-!
# The names that Veil writes into a model

Veil writes the definitions and the statements of a model as text, with plain
identifiers such as `And`, `VeilM.assume` or `Option.some`, and Lean reads them in
the namespace of the model and among its variables. A declaration or a variable of
the model that is called like one of them would take its place, and the model
would say something else than it seems to.

Lean records for every identifier what it was read as. After each command inside a
Veil model, `veilNamesLinter` looks at every identifier that Veil wrote, and
reports one that was read as something else than what Veil means by it. How the
other declaration or variable got there makes no difference. An error can be
dropped, with `#guard_msgs`, so what was found is also kept for `formalizes`, which
links no formula of such a model. Lean runs no linter for a command that quotes
`#guard_msgs` inside it, so the names in such a command are left to review.

What Veil means by a name of one component, such as `And`, and the variables that it
binds itself, are the data of `Kukw.VeilNames.Data`. It is recorded from a model
that uses no such name itself, in `KukwTest.VeilNames`, which checks that the data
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
  /-- A variable: whether it is applied to arguments, whether it is a type, and whether the user has named it where the command binds it. -/
  | variable (applied isType ofUser : Bool)
  /-- A variable that Veil binds, for an identifier of the source, where a variable that the user has named so is hidden by it. -/
  | hiding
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

/-- The variables that a command binds, as far as the information of Lean has their binders. -/
structure Binders where
  /-- Those whose binder is in the source. -/
  ofUser : FVarIdSet := {}
  /-- Those whose binder the command wrote. -/
  written : FVarIdSet := {}

/-- The variables that are bound in `tree`, added to `found`. -/
partial def bindersOf (tree : InfoTree) (found : Binders := {}) : Binders :=
  match tree with
  | .context _ tree => bindersOf tree found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofTermInfo { stx := .ident source .., expr := .fvar id, isBinder := true, .. } =>
        if source matches .original .. then { found with ofUser := found.ofUser.insert id }
        else { found with written := found.written.insert id }
      | _ => found
    children.foldl (fun found tree => bindersOf tree found) found

/-- Whether the user has bound another variable than `id` with the name `name` in `lctx`. -/
def Binders.hasOther (binders : Binders) (lctx : LocalContext) (id : FVarId) (name : Name) : Bool :=
  lctx.any fun other => other.fvarId != id && other.userName == name && binders.ofUser.contains other.fvarId

/--
Whether the variable `id` with the name `name` is one that the user has bound. Lean
binds a `let mut` variable again, without a binder, after an `if` or a loop that
changes it, and it is still the one of the user.
-/
def Binders.isOfUser (binders : Binders) (lctx : LocalContext) (id : FVarId) (name : Name) : Bool :=
  binders.ofUser.contains id || (!binders.written.contains id && binders.hasOther lctx id name)

/--
The identifiers in `tree` that no position in the source has, so that a command
wrote them, and those of the source that were read as a variable of Veil although
the user has bound one of the same name. An identifier with macro scopes cannot be read as something of the
user, and one that declares something is not read. `parent` is the enclosing term,
`binders` are those of `bindersOf`. An identifier that was read as a
constant for which `isHarmless` holds, and whose name ends in it, is left out. `mctx` gives the types that
Lean has found for them.
-/
partial def writtenIdentifiers (tree : InfoTree) (binders : Binders) (isHarmless : Name → Bool)
    (found : Array Written := #[])
    (parent : Syntax := .missing) (mctx : MetavarContext := {}) : Array Written :=
  match tree with
  | .context (.commandCtx { mctx, .. }) tree => writtenIdentifiers tree binders isHarmless found parent mctx
  | .context _ tree => writtenIdentifiers tree binders isHarmless found parent mctx
  | .hole _ => found
  | .node info children =>
    let (found, parent) := match info with
      | .ofTermInfo { stx, expr, isBinder, lctx, .. } =>
        match stx with
        | .ident source _ name _ =>
          if isBinder || name.hasMacroScopes then (found, stx)
          else if source matches .original .. then
            match expr with
            | .fvar id =>
              let hides := !binders.ofUser.contains id && binders.written.contains id && binders.hasOther lctx id name
              (if hides then found.push { name, reading := .hiding } else found, stx)
            | _ => (found, stx)
          else match expr.getAppFn.consumeMData with
            | .const constant _ =>
              if name.isSuffixOf constant && isHarmless constant then (found, stx)
              else (found.push { name, reading := .constant constant }, stx)
            | .fvar id =>
              let isType := (lctx.find? id).any fun variable_ =>
                (instantiateMVarsCore mctx variable_.type).1.cleanupAnnotations.isSort
              (found.push { name, reading := .variable (appliesTo parent name) isType (binders.isOfUser lctx id name) }, stx)
            | _ => (found, stx)
        | _ => (found, stx)
      | _ => (found, parent)
    children.foldl (fun found tree => writtenIdentifiers tree binders isHarmless found parent mctx) found

/-- What is known of the names that Veil writes. -/
structure Data where
  /-- What Veil means by each name. -/
  meanings : NameMap (List Name)
  /-- The first components of the names that have several. -/
  namespaces : NameSet
  /-- The names of the variables that Veil binds. -/
  variables : NameSet

/-- The data of the lists `names` and `variables`. -/
def Data.of (names : List (Name × List Name)) (variables : List Name) : Data where
  meanings := .ofList names _
  namespaces := names.foldl (fun set (name, _) => if name.isAtomic then set else set.insert name.getRoot) {}
  variables := .ofList variables

/-- The data of `Kukw.VeilNames.Data`. -/
def data : Data := .of veilNames veilVariables

/--
The data `data` with the names that depend on the Veil model `mod`. Veil binds a
variable for each component of the state, such as `leader`, `leader_conc` and
`__veil_leader`, from which it puts the state together for a ghost relation. In a
`transition`, these are `leader`, `leaderconc` and, for the next state, `leader'`
and `leaderconc'`. And its names of what it makes for the model start with the name of the model.
-/
def Data.forModel (data : Data) (mod : Veil.Module) : Data :=
  { data with
    namespaces := data.namespaces.insert mod.name.getRoot
    variables := mod.signature.foldl (init := data.variables) fun variables component =>
      let name := component.name
      let names := [name, name.appendAfter "_conc", Veil.mkVeilImplementationDetailName name]
      let ofTransition := if component.mutability matches .immutable then [] else
        ["conc", "'", "conc'"].map name.appendAfter
      (names ++ ofTransition).foldl .insert variables }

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
component of a longer name, such as `Option` of `Option.some`, anywhere, unless it
is a type itself. And it takes the place of a variable that Veil binds, such as
`st` or one for a component of the state, when the user has named it.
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
  | .variable applied isType ofUser =>
    (data.meanings.contains name && (applied || (!isType && name.toString.toList.head?.any (·.isUpper)))) ||
      (name.isAtomic && !isType && data.namespaces.contains name) ||
      (ofUser && data.variables.contains name)
  | .hiding => data.variables.contains name

/-- The identifiers of the current command, as far as it has been elaborated, that Lean read as something else than what Veil means by them. -/
def misreadHere (mod : Veil.Module) : CommandElabM (Array Written) := do
  let env ← getEnv
  let trees ← getInfoTrees
  let binders := trees.foldl (fun found tree => bindersOf tree found) {}
  let modules ← veilModules env
  let isOfVeil (constant : Name) := (env.getModuleIdxFor? constant).any (modules.contains ·.toNat)
  let written := trees.foldl (fun found tree => writtenIdentifiers tree binders isOfVeil found) #[]
  return written.filter (·.isMisread env modules mod.name (data.forModel mod))

/--
A parameter that the command `stx` declares in the Veil model `mod` and that the
state hides, if there is one. In a ghost relation, a ghost function and a
`transition`, Veil binds the components of the state after the parameters. So a
parameter that is called like one of them is never seen: with a component
`leader`, `ghost relation chosen (leader : node) := voted leader` speaks of the
leader of the state. A `theory` ghost sees the immutable components only, and a
`transition` also those of the next state, such as `leader'`.
-/
def hiddenParameter? (mod : Veil.Module) (stx : Syntax) : Option Name := do
  let kinds := [``Veil.ghostRelationDefinition, ``Veil.ghostFunctionDefinition, ``Veil.transitionDefinition]
  let command ← stx.find? fun s => kinds.any s.isOfKind
  let ofTransition := command.isOfKind ``Veil.transitionDefinition
  let ofTheory := !ofTransition && !command[0].isNone
  let hides (name : Name) := mod.signature.any fun c =>
    if c.mutability matches .immutable then c.name == name
    else !ofTheory && (c.name == name || (ofTransition && c.name.appendAfter "'" == name))
  command.getArgs.toList.firstM fun argument => do
    guard (argument.isNone == false)
    let binders := if argument.isOfKind nullKind then argument[0] else argument
    guard (binders.isOfKind ``Lean.explicitBinders)
    let binder ← binders.find? fun s =>
      s.isOfKind ``Lean.binderIdent && s[0].isIdent && hides s[0].getId.eraseMacroScopes
    return binder[0].getId.eraseMacroScopes

/-- A name of a Veil model that was read as something else than what Veil means by it, or a parameter or a variable that the state hides. -/
structure Misread where
  /-- The full name of the model. -/
  model : Name
  /-- The name. -/
  name : Name
  /-- Where the command ends in the source. -/
  stop : String.Pos.Raw
  /-- The hash of the source up to there. The editor reads a file again when it changes, and what was found in another version of the source does not count. -/
  source : UInt64
  deriving Inhabited

/-- The hash of the source `source` up to `stop`. -/
def sourceHash (source : String) (stop : String.Pos.Raw) : UInt64 :=
  hash (String.Pos.Raw.extract source 0 stop)

/-- What `veilNamesLinter` has found. Linters cannot change the environment. -/
initialize misreadRef : IO.Ref (Array Misread) ← IO.mkRef #[]

/--
A name of the Veil model `mod` that `veilNamesLinter` has found in the source
that is being elaborated. Linters run beside the commands that follow, so one may
still be missing here, but then its error is reported: `#guard_msgs`, which can
drop it, waits for the linters of its command. What the current command has read
itself counts too.
-/
def misreadName? (mod : Veil.Module) : CommandElabM (Option Name) := do
  if let some written := (← misreadHere mod)[0]? then return some written.name
  let source := (← getFileMap).source
  return ((← misreadRef.get).find? fun found =>
    found.model == mod.name && found.source == sourceHash source found.stop).map (·.name)

-- kukw: implements TRACE_001
/--
Reports, after a command inside a Veil model, each name that Veil wrote and that
Lean read as something else than what Veil means by it, and a parameter or a
variable that the state hides.
-/
def veilNamesLinter : Linter where
  run stx := do
    let some mod := (Veil.localEnv.getState (← getEnv)).currentModule | return
    let mut reported : NameSet := {}
    let source := (← getFileMap).source
    let stop := stx.getTailPos?.getD source.rawEndPos
    let keep (name : Name) : CommandElabM Unit :=
      misreadRef.modify (·.push { model := mod.name, name, stop, source := sourceHash source stop })
    let hidden (name : Name) (what : String) :=
      let isOfState := mod.signature.any fun c => c.name == name || c.name.appendAfter "'" == name
      let meant := if isOfState then "a component of the state" else "a variable that Veil binds"
      m!"in the model {mod.name}, '{name}' means {meant} here, which hides the {what} of that name: give the {what} another name"
    if let some name := hiddenParameter? mod stx then
      reported := reported.insert name
      keep name
      logErrorAt stx (hidden name "parameter")
    for { name, reading } in ← misreadHere mod do
      if reported.contains name then continue
      reported := reported.insert name
      keep name
      if reading matches .hiding then
        logErrorAt stx (hidden name "variable")
        continue
      let other := match reading with
        | .constant constant => s!"'{privateToUserName constant}'"
        | _ => "a variable of that name"
      logErrorAt stx m!"Veil writes the name '{name}' into the model {mod.name}, and Lean reads {other} in its place, so that the model says something else than it seems to: give it another name"

initialize addLinter veilNamesLinter

end Kukw.VeilNames

end
