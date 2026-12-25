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
links no formula of such a model.

What Veil means by each name is the data of `Kukw.VeilNames.Data`. It is recorded
from a model that uses no such name itself, in `KukwTest.VeilNames`, which checks
that the data is up to date, such as after an upgrade of Veil.
-/

public meta section

namespace Kukw.VeilNames

open Lean Elab Command

/-- What an identifier was read as. -/
inductive Reading where
  /-- A constant. -/
  | constant (name : Name)
  /-- A variable, and whether it is applied to arguments. -/
  | variable (applied : Bool)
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
The identifiers in `tree` that no position in the source has, so that a command
wrote them. An identifier with macro scopes cannot be read as something of the
user, and one that declares something is not read. What tactics elaborate is left out: it is part of a proof, which Lean
checks, and not of a statement. `parent` is the
enclosing term.
-/
partial def writtenIdentifiers (tree : InfoTree) (found : Array Written := #[])
    (parent : Syntax := .missing) : Array Written :=
  match tree with
  | .context _ tree => writtenIdentifiers tree found parent
  | .hole _ => found
  | .node (.ofTacticInfo _) _ => found
  | .node info children =>
    let (found, parent) := match info with
      | .ofTermInfo { stx, expr, isBinder, .. } =>
        match stx with
        | .ident source _ name _ =>
          if isBinder || source matches .original .. || name.hasMacroScopes then (found, stx)
          else match expr.getAppFn.consumeMData with
            | .const constant _ => (found.push { name, reading := .constant constant }, stx)
            | .fvar _ => (found.push { name, reading := .variable (appliesTo parent name) }, stx)
            | _ => (found, stx)
        | _ => (found, stx)
      | _ => (found, parent)
    children.foldl (fun found tree => writtenIdentifiers tree found parent) found

/-- What Veil means by each name, from `veilNames`. -/
def meanings : NameMap (List Name) := .ofList veilNames _

/-- The first components of the names of `veilNames` that have several. -/
def namespaces : NameSet :=
  veilNames.foldl (fun set (name, _) => if name.isAtomic then set else set.insert name.getRoot) {}

/-- Whether the constant `constant` is what `meant` is defined as, such as `PUnit.unit` for `Unit.unit`, for which Lean may take it. -/
def isDefinitionOf (env : Environment) (constant meant : Name) : Bool :=
  ((env.find? meant).bind (·.value?)).any (·.getLambdaBody.getAppFn.isConstOf constant)

/--
Whether Lean read an identifier as something else than what Veil means by it.

Veil also writes the names of the user's own variables, such as a parameter `id`
of an action, which it passes on as an argument. So a variable takes the place of
a function only where it is applied. It takes the place of a type or a proposition,
such as `False`, whose name starts with a capital letter, and of the first
component of a longer name, such as `Option` of `Option.some`, anywhere.
-/
def Written.isMisread (env : Environment) (written : Written) (meanings : NameMap (List Name)) (namespaces : NameSet) : Bool :=
  let { name, reading, .. } := written
  match reading with
  | .constant constant =>
    (meanings.find? name).any fun meant => !meant.contains constant && !meant.any (isDefinitionOf env constant)
  | .variable applied =>
    (meanings.contains name && (applied || (name.toString.toList.head?.any (·.isUpper)))) ||
      (name.isAtomic && namespaces.contains name)

/-- The identifiers of the current command, as far as it has been elaborated, that Lean read as something else than what Veil means by them. -/
def misreadHere : CommandElabM (Array Written) := do
  let env ← getEnv
  return (← getInfoTrees).foldl (init := #[]) fun found tree =>
    found ++ (writtenIdentifiers tree).filter (·.isMisread env meanings namespaces)

/-- A name of a Veil model that was read as something else than what Veil means by it. -/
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
A name of the Veil model `model` that `veilNamesLinter` has found in the source
that is being elaborated. Linters run beside the commands that follow, so one may
still be missing here, but then its error is reported: `#guard_msgs`, which can
drop it, waits for the linters of its command. What the current command has read
itself counts too.
-/
def misreadName? (model : Name) : CommandElabM (Option Name) := do
  if let some written := (← misreadHere)[0]? then return some written.name
  let source := (← getFileMap).source
  return ((← misreadRef.get).find? fun found =>
    found.model == model && found.source == sourceHash source found.stop).map (·.name)

-- kukw: implements TRACE_001
/--
Reports, after a command inside a Veil model, each name that Veil wrote and that
Lean read as something else than what Veil means by it.
-/
def veilNamesLinter : Linter where
  run stx := do
    let some mod := (Veil.localEnv.getState (← getEnv)).currentModule | return
    let mut reported : NameSet := {}
    let source := (← getFileMap).source
    let stop := stx.getTailPos?.getD source.rawEndPos
    for { name, reading } in ← misreadHere do
      if reported.contains name then continue
      reported := reported.insert name
      misreadRef.modify (·.push { model := mod.name, name, stop, source := sourceHash source stop })
      let other := match reading with
        | .constant constant => s!"'{privateToUserName constant}'"
        | .variable _ => "a variable of that name"
      logErrorAt stx m!"Veil writes the name '{name}' into the model {mod.name}, and Lean reads {other} in its place, so that the model says something else than it seems to: give it another name"

initialize addLinter veilNamesLinter

end Kukw.VeilNames

end
