module

public import Lean
public import Kukw.TraceLink.Basic
public import Kukw.VeilNames.Data
public meta import Kukw.TraceLink.Basic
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
  /-- A variable: whether it is applied to arguments, whether it is a type, and whether it is one of the user. -/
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

/-- What the information of Lean tells of the variables that a command binds. -/
structure Binders where
  /-- The variables whose binder is in the source. -/
  ofUser : FVarIdSet := {}
  /-- The variables whose binder Veil wrote. It has no position at all, unlike the one that Lean writes when it binds a variable again, for a `match` for example. -/
  ofVeil : FVarIdSet := {}
  /-- The names for which Veil binds a variable where one of the user has the same name, and hides it. -/
  hidden : NameSet := {}
  /-- The names that the source has for variables. -/
  named : NameSet := {}
  /-- The variables that Lean binds again in a `match`: their binder has a position, but not one of the source. -/
  again : FVarIdSet := {}
  /-- The names of the parameters of the model, which are bound before the command. -/
  parameters : NameSet := {}
  /-- The names of the variables that Veil names after the components of the state, as `componentNames` gives them. -/
  components : NameSet := {}

/-- What `tree` tells of the variables that are bound in it, added to `found`. -/
partial def bindersOf (tree : InfoTree) (found : Binders := {}) : Binders :=
  match tree with
  | .context _ tree => bindersOf tree found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofTermInfo { stx := .ident source _ name _, expr := .fvar id, isBinder := true, lctx, .. } =>
        match source with
        | .original .. => { found with ofUser := found.ofUser.insert id, named := found.named.insert name }
        | .none =>
          let hides := lctx.any fun other => other.fvarId != id && other.userName == name && found.ofUser.contains other.fvarId
          { found with ofVeil := found.ofVeil.insert id, hidden := if hides then found.hidden.insert name else found.hidden }
        | .synthetic .. => { found with again := found.again.insert id }
      | .ofTermInfo { stx := .ident (.original ..) _ name _, expr := .fvar _, .. } => { found with named := found.named.insert name }
      | _ => found
    children.foldl (fun found tree => bindersOf tree found) found

/-- Whether another variable than `id` with the name `name` is in `lctx` whose binder is in the source. -/
def Binders.hasOther (binders : Binders) (lctx : LocalContext) (id : FVarId) (name : Name) : Bool :=
  lctx.any fun other => other.fvarId != id && other.userName == name && binders.ofUser.contains other.fvarId

/--
Whether an identifier of the source with the name `name` means a variable `id` of
Veil that hides one of the user. `id` can also be a component of the state that Lean
has bound again, for which there is no binder.
-/
def Binders.hides (binders : Binders) (lctx : LocalContext) (id : FVarId) (name : Name) : Bool :=
  !binders.ofUser.contains id && binders.hasOther lctx id name &&
    (binders.ofVeil.contains id || (binders.components.contains name && binders.hidden.contains name))

/--
The components of the state for which `veil_exact_state` takes the field of the
state from a variable that Veil has not bound, where `lctx` is what it sees. Outside
an action, it looks for a variable with the name of the component, and when the
value of this variable is `FieldRepresentation.get c`, it takes `c`.
-/
def Binders.takenFields (binders : Binders) (lctx : LocalContext) (mctx : MetavarContext) : List Name :=
  if lctx.any fun variable_ => variable_.isImplementationDetail && variable_.userName == Veil.currentStateBindingName then []
  else binders.components.toList.filter fun name =>
    (lctx.findFromUserName? name).any fun variable_ => !binders.ofVeil.contains variable_.fvarId &&
      (variable_.value? (allowNondep := true)).any fun value =>
        let value := (instantiateMVarsCore mctx value).1.cleanupAnnotations
        let value := if value.isAppOfArity ``id 2 then value.appArg!.cleanupAnnotations else value
        value.isAppOf ``Veil.FieldRepresentation.get

/--
Whether the variable `id`, as which `ident` was read, is one of the user, as far as
it is known. When Lean binds a variable again, the information has no binder of the
source for it: after an `if` that changes a `let mut` variable, in a `match`, or in a
tactic such as `induction`. Such a variable is one of the user when another one of
the user with its name is still there. It also is when the source has its name and
Veil wrote `ident` itself, not as a copy of what the source has, if a `match` binds
it or if the name is one of the model, because the information has the binder that
Veil writes for such a name. Only a parameter of the model has none, which comes
before all that the command binds, and a component of the state in an action, which
Lean knows as an implementation detail.
-/
def Binders.isOfUser (binders : Binders) (lctx : LocalContext) (id : FVarId) (ident : Syntax) : Bool :=
  let name := ident.getId
  let isParameter (variable_ : LocalDecl) := binders.parameters.contains name && !lctx.any fun other =>
    other.index < variable_.index && (binders.ofUser.contains other.fvarId || binders.ofVeil.contains other.fvarId)
  let isDetail (variable_ : LocalDecl) := variable_.isImplementationDetail && !name.isImplementationDetail
  let isOfModel := binders.parameters.contains name || binders.components.contains name
  binders.ofUser.contains id || (!binders.ofVeil.contains id && (binders.hasOther lctx id name ||
    (ident.getHeadInfo matches .none && binders.named.contains name && (isOfModel || binders.again.contains id) &&
      (lctx.find? id).any fun variable_ => !isParameter variable_ && !isDetail variable_)))

/--
The identifiers in `tree` that no position in the source has, so that a command
wrote them, and those of the source that mean a variable of Veil although the user
has bound one of the same name. The names of `Binders.takenFields` count as written
too. An identifier with macro scopes cannot be read as
something of the user, and one that declares something is not read. `parent` is the
enclosing term, and `binders` is what `bindersOf` tells. An identifier that was read as
a constant for which `isHarmless` holds, and whose name ends in it, is left out.
`mctx` gives the types that Lean has found for them.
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
              (if binders.hides lctx id name then found.push { name, reading := .hiding } else found, stx)
            | _ => (found, stx)
          else match expr.getAppFn.consumeMData with
            | .const constant _ =>
              if name.isSuffixOf constant && isHarmless constant then (found, stx)
              else (found.push { name, reading := .constant constant }, stx)
            | .fvar id =>
              let isType := (lctx.find? id).any fun variable_ =>
                (instantiateMVarsCore mctx variable_.type).1.cleanupAnnotations.isSort
              (found.push { name, reading := .variable (appliesTo parent name) isType (binders.isOfUser lctx id stx) }, stx)
            | _ => (found, stx)
        | _ => (found, stx)
      | .ofTacticInfo { stx, mctxBefore, goalsBefore := goal :: _, .. } =>
        if !stx.isOfKind ``Veil.veil_exact_state then (found, parent)
        else
          let names := ((mctxBefore.findDecl? goal).map fun goal => binders.takenFields goal.lctx mctxBefore).getD []
          (found ++ names.toArray.map fun name => { name, reading := .variable false false true }, parent)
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
The data `data` with the names that depend on the Veil model `mod`: those of
`componentNames`, the parameters of the model, which Veil passes on by their names,
and the name of the model, with which the names of what Veil makes for it start.
-/
def Data.forModel (data : Data) (mod : Veil.Module) : Data :=
  { data with
    namespaces := data.namespaces.insert mod.name.getRoot
    variables := mod.parameters.foldl (·.insert ·.name) ((componentNames mod).foldl .insert data.variables) }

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
`st` or one for a component of the state, when it is one of the user.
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
  let binders := trees.foldl (fun found tree => bindersOf tree found) {
    parameters := .ofList (mod.parameters.map (·.name)).toList, components := componentNames mod }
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

-- kukw: implements TRACE_001
/--
The actions and transitions that the source declares in the Veil model `mod`, but
that the model does not have. Veil keeps the model in the scope of the command, so
one below `set_option … in`, or in a `section` or a `namespace`, is lost when this
scope ends, without an error. Its definitions stay. `<action>.do` and `<action>.ext`
are those that Veil makes for each action, and not for a `procedure`, which works
when it is lost. The type of `<action>.do` names the state of its model, which tells
the actions of `mod` from those of another model, also of `Ring.Small` for `Ring`.
-/
def lostActions (env : Environment) (mod : Veil.Module) : Array Name :=
  let state := mod.name ++ Veil.stateName
  let known := mod.procedures.map (mod.name ++ ·.name)
  let lost := env.constants.map₂.foldl (init := #[]) fun lost name info =>
    match privateToUserName name with
    | .str declared "do" =>
      let hasExternal := env.contains (.str name.getPrefix "ext")
      let isOfModel := info.type.getUsedConstants.any (privateToUserName · == state)
      if hasExternal && isOfModel && !known.contains declared then lost.push declared else lost
    | _ => lost
  lost.qsort (·.toString < ·.toString)

/-- What is wrong with the model `mod` that has lost the actions `lost`, and what to write instead. -/
def lostActionsMessage (mod : Veil.Module) (lost : Array Name) : MessageData :=
  m!"Veil has left {", ".intercalate (lost.map (s!"'{·}'")).toList} out of the model {mod.name}, because the scope in which it is declared has ended: declare it directly in the model, not below `set_option … in` or `open … in`, or in a `section` or a `namespace`"

/-- A declaration of the source for which Veil reports an error, that comes after a link, or that is a command of Veil's `program`. -/
structure Rejected where
  /-- What it declares, as the source calls it, such as `action`, or the command itself for `veil module`, `#gen_state`, `#gen_spec` and those of a `program`. -/
  what : String
  /-- Whether the model has a declaration of the same name right after it, so that a later one cannot correct it. -/
  isSecond : Bool
  /-- Whether a link before it states the formula of a property of the model. Such a link comes after `#gen_spec`, after which Veil takes no declaration, so the source cannot correct it. -/
  isLinked : Bool
  /-- Whether it is a command of Veil's `program`, which counts without an error too. -/
  isOfProgram : Bool := false

/-- Whether `kind`, as Veil records a declaration of a model, is that of a declaration that the source calls `what`. -/
def isKindOf (what : String) (kind : Veil.DeclarationKind) : Bool :=
  match kind with
  | .procedure info => match info with
    | .initializer => what == "after_init"
    | .action .. => what == "action" || what == "transition"
    | .procedure .. => what == "procedure"
  | .derivedDefinition .. => what == "ghost definition"
  | .stateComponent .. => what == "component of the state"
  | .moduleParameter => what == "type" || what == "parameter"
  | _ => false

/--
What the command `stx` declares in a Veil model and its name, for a declaration that
says what the model does. Without an assumption or an invariant, less is taken as
given, so that no proof gets easier.
-/
def declared? (stx : Syntax) : Option (String × Name × Syntax) :=
  let whats : List (SyntaxNodeKind × String) := [(``Veil.transitionDefinition, "transition"),
    (``Veil.initializerDefinition, "after_init"), (``Veil.ghostRelationDefinition, "ghost definition"),
    (``Veil.ghostFunctionDefinition, "ghost definition"), (``Veil.stateComponentDeclaration, "component of the state"),
    (``Veil.typeDeclaration, "type"), (``Veil.enumDeclaration, "type"), (``Veil.parameterDeclaration, "parameter"),
    (``Veil.procedureDefinition, "procedure"), (``Veil.procedureDefinitionWithSpec, "procedure")]
  whats.firstM fun (kind, what) => do
    let command ← stx.find? (·.isOfKind kind)
    let what := if what == "procedure" && command[0].isOfKind ``Veil.actionKind then "action" else what
    let name := if what == "after_init" then `initializer else ((command.find? (·.isIdent)).map (·.getId)).getD .anonymous
    return (what, name, command)

/--
The first keyword of a command of Veil's `program` in `stx`, if there is one: of
`network`, `message`, `var` or `program`. From these commands, Veil writes the plain
ones that make the model, such as `ghost relation halted (n : node)`, in the scope of
the model, with names and declarations that are not in the source. So a component `n`
of the state changes what `halted` means. `#desugar_program` prints the plain
commands. When they are in the source instead, everything here looks at them.
-/
def programCommand? (stx : Syntax) : Option String := do
  let command ← stx.find? fun s => s.isOfKind ``Veil.networkDeclaration || s.isOfKind ``Veil.Distributed.messageDeclaration ||
    s.isOfKind ``Veil.Distributed.varDeclaration || s.isOfKind ``Veil.Distributed.programDeclaration
  return command[0].getAtomVal.trimAscii.toString

/--
The declaration of the command `stx` for which Veil reports an error, and its name,
where `mod` is the Veil model after the command. `#guard_msgs` can drop this error.
After a link with a formula, any declaration counts, because nothing is proved about
it. `#gen_state` and `#gen_spec` count as well: Veil takes them as done, also when it
reports an error for them. So does a property that Veil takes in spite of an error,
because this can be one of the state, which the first property makes when there is no
`#gen_state`.

A `veil module` with the name of a model that has a state already counts too. Veil does
not go on with that model: it starts another one, whose definitions cannot replace
those of the first one. So does each command of Veil's `program`, as `programCommand?`
finds it, with or without an error.
-/
def rejected? (mod : Veil.Module) (stx : Syntax) : CommandElabM (Option (Name × Rejected)) := do
  let env ← getEnv
  let hasErrors := (← get).messages.hasErrors
  let isLinked (_ : Unit) := (traceLinks env).any fun link =>
    (link.temporalProof.getD #[]).contains (mod.name ++ progressTheoremName)
  let has (kind : SyntaxNodeKind) := (stx.find? (·.isOfKind kind)).isSome
  if has ``Veil.moduleDeclaration then
    let isAgain := env.contains (mod.name ++ Veil.stateName) || env.contains (mod.name ++ Veil.theoryName)
    return if isAgain then some (`«veil module», { what := "veil module", isSecond := true, isLinked := isLinked () }) else none
  if let some what := programCommand? stx then
    return some (.mkSimple what, { what, isSecond := true, isLinked := isLinked (), isOfProgram := true })
  for (kind, what, isDone) in [(``Veil.genState, "#gen_state", mod._stateDefined), (``Veil.genSpec, "#gen_spec", mod._specFinalizedAt.isSome)] do
    if has kind then
      return if hasErrors then some (.mkSimple what, { what, isSecond := isDone, isLinked := isLinked () }) else none
  if hasErrors then
    let taken := mod.assertions.map (fun a => (a.name, a.userSyntax)) ++ mod.temporalProperties.map (fun p => (p.name, p.userSyntax))
    let isHere (declaration : Syntax) := declaration.getPos?.any fun pos =>
      stx.getPos?.any (· ≤ pos) && stx.getTailPos?.any (pos < ·)
    if let some (name, _) := taken.find? (isHere ·.2) then
      return some (name, { what := "property", isSecond := true, isLinked := isLinked () })
  let some (what, name, command) := declared? stx | return none
  let isLost := what matches "action" | "transition" &&
    !mod.procedures.any fun p => p.name == name && p.userSyntax.getPos? == command.getPos?
  unless hasErrors || isLost || isLinked () do return none
  return some (name, { what, isSecond := mod._declarations.contains name, isLinked := isLinked () })

/-- How a message calls the declaration `name`, which the source calls `what`. -/
def Rejected.describe (rejected : Rejected) (name : Name) : String :=
  if rejected.what == "after_init" || rejected.what.startsWith "#" then s!"`{rejected.what}`" else s!"{rejected.what} '{name}'"

/-- What is wrong with the model `model`, which does not have its declaration `name` as the source has it, and what to do. -/
def rejectedMessage (model : Name) (rejected : Rejected) (name : Name) : MessageData :=
  if rejected.what == "veil module" then
    m!"there is a Veil model {model} already, and Veil does not go on with it here, but mixes the two: write the whole model in one `veil module`, or give this one another name"
  else if rejected.isOfProgram then
    m!"the Veil model {model} has a `{rejected.what}`, and Veil writes declarations for its `program` that the source does not have, so that the model may say something else than it seems to: put `#desugar_program` after the `program`, and replace its `network`, `message`, `var` and `program` by the plain commands that Veil prints"
  else
    m!"the Veil model {model} does not have the {rejected.describe name} as the source declares it, because Veil reports an error for this declaration: correct it or remove it"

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
  /-- Set when it is the name of a declaration that Veil has rejected, as `rejected?` finds it. -/
  rejected : Option Rejected := none
  deriving Inhabited

/-- The hash of the source `source` up to `stop`. -/
def sourceHash (source : String) (stop : String.Pos.Raw) : UInt64 :=
  hash (String.Pos.Raw.extract source 0 stop)

/-- What `veilNamesLinter` has found. Linters cannot change the environment. -/
initialize misreadRef : IO.Ref (Array Misread) ← IO.mkRef #[]

/--
Waits for the linters of the commands before the current one, which run beside the
commands that follow. Lean keeps what they find for its log as tasks, which are done
when the linters are.
-/
def waitForLinters : CommandElabM Unit := do
  for task in (← get).codeQualityEntryTasks do discard <| IO.wait task

/--
What `veilNamesLinter` has found until now, in the order of the source, for the
commands before the current one and maybe for others. Linters of several commands can
run at the same time, and keep it in any order.
-/
def misreadUntilNow : CommandElabM (Array Misread) := do
  waitForLinters
  return (← misreadRef.get).insertionSort (·.stop < ·.stop)

/--
What `veilNamesLinter` has found in the model `mod` before the command that is being
elaborated. When the editor reads a file again, what it has found after this command
is still there, and does not count yet.
-/
def misreadBefore (mod : Veil.Module) : CommandElabM (Array Misread) := do
  let source := (← getFileMap).source
  let start := (← getRef).getPos?.getD source.rawEndPos
  return (← misreadUntilNow).filter fun found =>
    found.model == mod.name && found.stop ≤ start && found.source == sourceHash source found.stop

/--
A name of the Veil model `mod` that `veilNamesLinter` has found in the source
that is being elaborated. What the current command has read itself and what `clash?`
finds count too.
-/
def misreadName? (mod : Veil.Module) : CommandElabM (Option Name) := do
  if let some written := (← misreadHere mod)[0]? then return some written.name
  if let some (_, name) := clash? mod then return some name
  return ((← misreadBefore mod).find? (·.rejected.isNone)).map (·.name)

/--
A declaration that Veil has rejected in the model `mod`, as `veilNamesLinter` has
found it in the source that is being elaborated, and its name, unless the source
corrects it: the model has one of this name and kind only since then.
-/
def rejectedDeclaration? (mod : Veil.Module) : CommandElabM (Option (Rejected × Name)) := do
  return (← misreadBefore mod).findSome? fun found => do
    let rejected ← found.rejected
    guard (rejected.isSecond || !(rejected.what.startsWith "#" || mod._declarations[found.name]?.any (isKindOf rejected.what)))
    return (rejected, found.name)

/--
Reports, at the end of the file, each declaration in a model after a link with a
formula, which could not find it. No `#guard_msgs` can be in front of the end of the
file.
-/
def reportDeclarationsAfterLinks : CommandElabM Unit := do
  let source := (← getFileMap).source
  for { model, name, stop, source := hash, rejected } in ← misreadUntilNow do
    let some rejected := rejected | continue
    if rejected.isLinked && hash == sourceHash source stop then
      logErrorAt (.atom (.synthetic stop stop) "") <|
        if rejected.what == "veil module" || rejected.isOfProgram then rejectedMessage model rejected name
        else m!"the {rejected.describe name} is declared in the Veil model {model} after a link with a formula, so nothing is proved about it: declare it before the `#gen_spec` of the model, or remove it"

-- kukw: implements TRACE_001
/--
Reports, after a command inside a Veil model, each name that Veil wrote and that
Lean read as something else than what Veil means by it, a parameter or a variable
that the state hides, and, at `#gen_spec`, names of the model that clash and the
actions that it has lost. It also keeps the declarations for which Veil reports an
error, for `formalizes`, because Veil reports these itself, and reports each one that
comes after a link, which `formalizes` cannot find, at the end of the file.
-/
def veilNamesLinter : Linter where
  run stx := do
    if Parser.isTerminalCommand stx then reportDeclarationsAfterLinks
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
    if let some (name, rejected) ← rejected? mod stx then
      misreadRef.modify (·.push { model := mod.name, name, stop, source := sourceHash source stop, rejected })
    if let some name := hiddenParameter? mod stx then
      reported := reported.insert name
      keep name
      logErrorAt stx (hidden name "parameter")
    if (stx.find? (·.isOfKind ``Veil.genSpec)).isSome then
      let lost := lostActions (← getEnv) mod
      unless lost.isEmpty do logErrorAt stx (lostActionsMessage mod lost)
      if let some (component, name) := clash? mod then
        reported := reported.insert name
        logErrorAt stx m!"in the model {mod.name}, Veil binds '{name}' for the component '{component}' of the state, so that the component or the parameter '{name}' of the model is not always seen: give one of the two another name"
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
