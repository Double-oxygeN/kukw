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

/-- What `record_veil_names` has recorded. -/
initialize recordedExt : EnvExtension (Array Written) ← registerEnvExtension (pure #[])

/-- Runs a command, and records the names that it wrote. -/
elab "record_veil_names " command:command : command => do
  elabCommand command
  let found := (← getInfoTrees).foldl (fun found tree => writtenIdentifiers tree found) #[]
  modifyEnv (recordedExt.modifyState · (· ++ found))

/-- The data that the records give: what Veil means by each name. Fails when a name was read as something that the check would report. -/
def recordedData : CommandElabM (List (Name × List Name)) := do
  let env ← getEnv
  let recorded := recordedExt.getState env
  let mut meant : NameMap NameSet := {}
  for { name, reading } in recorded do
    if let .constant constant := reading then
      if (env.getModuleIdxFor? constant).isSome && name.isSuffixOf constant then
        meant := meant.insert name (((meant.find? name).getD {}).insert constant)
  let namespaces : NameSet := meant.foldl (fun set name _ => if name.isAtomic then set else set.insert name.getRoot) {}
  let lists : NameMap (List Name) := meant.foldl (fun map name constants => map.insert name constants.toList) {}
  if let some written := recorded.find? (·.isMisread env lists namespaces) then
    throwError "Veil itself uses the name '{written.name}' for something else than it means elsewhere"
  let lt (a b : Name) : Bool := a.toString < b.toString
  return (meant.toArray.qsort (fun a b => lt a.1 b.1)).toList.map fun (name, constants) =>
    (name, (constants.toArray.qsort lt).toList)

/-- The list of `Kukw.VeilNames.Data` that holds the recorded data. -/
def recordedList : CommandElabM String := do
  let quoted (name : Name) := s!"`{name}"
  let lines := (← recordedData).map fun (name, constants) => s!"    ({quoted name}, [{", ".intercalate (constants.map quoted)}])"
  return s!"  [\n{",\n".intercalate lines}]"

end Kukw.VeilNames

end
