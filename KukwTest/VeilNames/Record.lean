module

public import Lean
public import Kukw.VeilNames
public meta import Kukw.VeilNames
public meta import Veil

/-!
The command `record_veil_names`, which records what Veil writes into a model, for
`KukwTest.VeilNames`.
-/

public meta section

namespace Kukw.VeilNames

open Lean Elab Command

/-- What `record_veil_names` has recorded: the identifiers that Veil wrote, and the names of its variables that `metVariables` gives. -/
initialize recordedExt : EnvExtension (Array Written × NameSet) ← registerEnvExtension (pure (#[], {}))

/-- The variables in `tree` that an identifier of the source binds or means. Veil binds one such as `N` in `flag N := false` itself, but the source has named it. -/
partial def sourceVariables (tree : InfoTree) (found : FVarIdSet := {}) : FVarIdSet :=
  match tree with
  | .context _ tree => sourceVariables tree found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofTermInfo { stx := .ident (.original ..) .., expr := .fvar id, .. } => found.insert id
      | _ => found
    children.foldl (fun found tree => sourceVariables tree found) found

/--
The names of the variables of Veil, which are not in `ofUser`, that can meet one of the
source: those that are in scope at an identifier of the source, and those that Veil
writes where a variable of the source has been bound after them.
-/
partial def metVariables (tree : InfoTree) (ofUser : FVarIdSet) (found : NameSet := {}) : NameSet :=
  match tree with
  | .context _ tree => metVariables tree ofUser found
  | .hole _ => found
  | .node info children =>
    let found := match info with
      | .ofTermInfo { stx := .ident source _ name _, expr := .fvar id, isBinder, lctx, .. } =>
        match source with
        | .original .. => lctx.foldl (init := found) fun found other =>
          if ofUser.contains other.fvarId || other.isAuxDecl then found else found.insert other.userName
        | .none =>
          let isMet := !isBinder && !ofUser.contains id && (lctx.find? id).any fun own =>
            lctx.any fun other => ofUser.contains other.fvarId && own.index < other.index
          if isMet then found.insert name else found
        | .synthetic .. => found
      | _ => found
    children.foldl (fun found tree => metVariables tree ofUser found) found

/--
The commands that write no new formula of the source, but declare a type, or put
together what the model has already. A variable that Veil binds around all of a formula
there is not seen in it when the source has bound another one of the same name.
-/
def assemblingKinds : List SyntaxNodeKind :=
  [``Veil.enumDeclaration, ``Veil.genState, ``Veil.genSpec, ``Veil.genTheorems]

/-- Runs a command, and records the names that it wrote, and the variables of Veil that can meet one of the source where `forbiddenHere` looks. -/
elab "record_veil_names " command:command : command => do
  elabCommand command
  let trees ← getInfoTrees
  let written := trees.foldl (fun found tree => writtenIdentifiers tree {} (fun _ _ _ => false) .lean found) #[]
  let ofUser := trees.foldl (fun found tree => sourceVariables tree found) {}
  let isOther := (command.raw.find? fun s => (``Veil.proveTemporalBy :: `Kukw.proveProgressBy :: assemblingKinds).any s.isOfKind).isSome
  let met := if isOther then {} else trees.foldl (fun found tree => metVariables tree ofUser found) {}
  modifyEnv (recordedExt.modifyState · fun (names, variables) => (names ++ written, met.foldl .insert variables))

/--
The data that the records give: what Veil means by each name, and the names of the
variables that it binds around the source. The names of the recorded model start with
`zz`. Fails when a name was read as something that the check would report.
-/
def recordedData (model : Name) : CommandElabM (List (Name × List Name) × List Name) := do
  let env ← getEnv
  let (recorded, met) := recordedExt.getState env
  let mut meant : NameMap NameSet := {}
  for { name, reading, .. } in recorded do
    if let .constant constant := reading then
      if (env.getModuleIdxFor? constant).isSome && name.isSuffixOf constant then
        meant := meant.insert name (((meant.find? name).getD {}).insert constant)
  let lt (a b : Name) : Bool := a.toString < b.toString
  let sorted (set : NameSet) : List Name := (set.toArray.qsort lt).toList
  let names := (meant.toArray.qsort (fun a b => lt a.1 b.1)).toList.map fun (name, constants) => (name, sorted constants)
  let variables := (sorted met).filter fun name => !name.hasMacroScopes && !name.isInaccessibleUserName &&
    !"zz".isPrefixOf name.toString && !"__veil_".isPrefixOf name.toString
  let modules ← veilModules env
  if let some written := recorded.find? (·.isMisread env modules model (.of names)) then
    throwError "Veil itself uses the name '{written.name}' for something else than it means elsewhere"
  return (names, variables)

/-- The lists of `Kukw.VeilNames.Data` that hold the recorded data. -/
def recordedLists (model : Name) : CommandElabM String := do
  let quoted (name : Name) := s!"`{name}"
  let (names, variables) ← recordedData model
  let lines := names.map fun (name, constants) => s!"    ({quoted name}, [{", ".intercalate (constants.map quoted)}])"
  return s!"  [\n{",\n".intercalate lines}]\n---\n  [\n{",\n".intercalate (variables.map fun name => s!"    {quoted name}")}]"

end Kukw.VeilNames

end
