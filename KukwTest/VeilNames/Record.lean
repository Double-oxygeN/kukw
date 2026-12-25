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
  let trees ← getInfoTrees
  let ofUser := trees.foldl (fun found tree => variablesOfUser tree found) {}
  let found := trees.foldl (fun found tree => writtenIdentifiers tree ofUser (fun _ => false) found) #[]
  modifyEnv (recordedExt.modifyState · (· ++ found))

/--
The data that the records give: what Veil means by each name, and the names of the
variables that it binds. The names of the recorded model start with `zz`. Fails
when a name was read as something that the check would report.
-/
def recordedData (model : Name) : CommandElabM (List (Name × List Name) × List Name) := do
  let env ← getEnv
  let recorded := recordedExt.getState env
  let mut meant : NameMap NameSet := {}
  let mut variables : NameSet := {}
  for { name, reading } in recorded do
    match reading with
    | .constant constant =>
      if (env.getModuleIdxFor? constant).isSome && name.isSuffixOf constant then
        meant := meant.insert name (((meant.find? name).getD {}).insert constant)
    | .hiding => pure ()
    | .variable _ _ ofUser =>
      if !ofUser && name.isAtomic && !name.toString.startsWith "zz" then variables := variables.insert name
  let lt (a b : Name) : Bool := a.toString < b.toString
  let sorted (set : NameSet) : List Name := (set.toArray.qsort lt).toList
  let names := (meant.toArray.qsort (fun a b => lt a.1 b.1)).toList.map fun (name, constants) => (name, sorted constants)
  let modules ← veilModules env
  if let some written := recorded.find? (·.isMisread env modules model (.of names (sorted variables))) then
    throwError "Veil itself uses the name '{written.name}' for something else than it means elsewhere"
  return (names, sorted variables)

/-- The lists of `Kukw.VeilNames.Data` that hold the recorded data. -/
def recordedLists (model : Name) : CommandElabM String := do
  let quoted (name : Name) := s!"`{name}"
  let (names, variables) ← recordedData model
  let lines := names.map fun (name, constants) => s!"    ({quoted name}, [{", ".intercalate (constants.map quoted)}])"
  return s!"  [\n{",\n".intercalate lines}]\n---\n  [\n{",\n".intercalate (variables.map fun name => s!"    {quoted name}")}]"

end Kukw.VeilNames

end
