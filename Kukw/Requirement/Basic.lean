module

public import Lean

/-!
# Requirements: data

The structures of requirements and requirement areas, and the environment
extensions that record which of them are declared. The commands that declare
them are in `Kukw.Requirement`.

The extensions and the functions that read them are not `meta`, so that a
program such as the `kukw` command can read them from an imported environment.
The functions read the entries of each module, so they also work in an
environment imported without loading the states of its extensions.
-/

public section

namespace Kukw

open Lean

/-- The formal level of a requirement: its strongest formal guarantee. -/
inductive FormalLevel where
  /-- Clarified, but not formalized. -/
  | none
  /-- A formal spec exists. -/
  | specified
  /-- The spec has passed model checking. -/
  | modelChecked
  /-- The properties of the spec are proved in Lean. -/
  | proved
  deriving Repr, DecidableEq, Inhabited

/--
A requirement area. It is declared with the `requirement_area` command, as
`Kukw.RequirementArea.<prefix>`, so that Lean rejects an area that is declared
in two modules when both are imported.
-/
structure RequirementArea where
  /-- The prefix of the IDs of the requirements of the area, such as `CORE`. -/
  name : Name
  /-- What the area covers. It is the doc comment of the declaration. -/
  description : String
  deriving Repr, Inhabited

/-- A clarified requirement. It is declared with the `requirement` command. -/
structure Requirement where
  /-- The stable ID, such as `CORE_001`. It is the name of the declaration. -/
  id : Name
  /-- The statement of the requirement, in natural language. It is the doc comment of the declaration. -/
  statement : String
  /-- A short title. -/
  title : String
  /-- The formal level decided during clarification. -/
  formalLevel : FormalLevel
  /-- The acceptance criteria: how to tell that the requirement is met. -/
  acceptance : List String := []
  deriving Repr, Inhabited

/-- The prefixes of the declared requirement areas. -/
initialize requirementAreaExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.requirementAreaExt
    addEntryFn := NameSet.insert
    addImportedFn := fun modules => modules.foldl (fun set entries => entries.foldl NameSet.insert set) {}
  }

/-- The IDs of the declared requirements, with the formal level decided for each. -/
initialize requirementExt : SimplePersistentEnvExtension (Name × FormalLevel) (NameMap FormalLevel) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.requirementExt
    addEntryFn := fun map (id, level) => map.insert id level
    addImportedFn := fun modules =>
      modules.foldl (fun map entries => entries.foldl (fun map (id, level) => map.insert id level) map) {}
  }

/-- The entries of `ext` in all modules of `env`: the imported ones, then the current one. -/
def allEntries [Inhabited α] [Inhabited σ] (ext : SimplePersistentEnvExtension α σ) (env : Environment) : Array α :=
  let imported := (List.range env.header.moduleNames.size).foldl
    (fun entries i => entries ++ ext.getModuleEntries env i) #[]
  imported ++ (ext.getEntries env).reverse.toArray

/-- The prefixes of the requirement areas declared in `env`. -/
def requirementAreas (env : Environment) : NameSet :=
  (allEntries requirementAreaExt env).foldl NameSet.insert {}

/-- The requirements declared in `env`, with the formal level decided for each. -/
def requirementFormalLevels (env : Environment) : NameMap FormalLevel :=
  (allEntries requirementExt env).foldl (fun map (id, level) => map.insert id level) {}

/-- The IDs of the requirements declared in `env`. -/
def requirementIds (env : Environment) : NameSet :=
  (requirementFormalLevels env).foldl (fun set id _ => set.insert id) {}

end Kukw

end
