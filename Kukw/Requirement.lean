module

public import Lean

/-!
# Requirements

The format of clarified requirements, as decided in
[decision 0002](../docs/decisions/0002-write-requirements-as-lean-declarations.md).

A requirement area is declared once with `requirement_area`, and a requirement
with `requirement`:

```lean
/-- The core of Kukw. -/
requirement_area CORE

/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .none
  acceptance := [
    "`kukw --version` prints `kukw` followed by the version on standard output."
  ]
```

The ID of a requirement is the name of its declaration. It consists of the
prefix of a declared area, an underscore, and a number padded with leading zeros
to three digits, such as `CORE_001` or `CORE_1000`.
The doc comment is the statement of the requirement. It explains the requirement
on its own: the questions asked during clarification are not recorded with it.

The commands work in files with and without Lean's module system. The
declarations they make are public, with their values exposed, so that other
modules, such as specs, can refer to them and read them. A `module` file that
uses the commands imports this module with `public import`.
-/

public section

namespace Kukw

open Lean Elab Command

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

/-- Registers an environment extension `name` that holds a set of names, collected across imported modules. -/
private meta def registerNameSetExtension (name : Name) : IO (SimplePersistentEnvExtension Name NameSet) :=
  registerSimplePersistentEnvExtension {
    name
    addEntryFn := NameSet.insert
    addImportedFn := fun modules => modules.foldl (fun set entries => entries.foldl NameSet.insert set) {}
  }

/-- The prefixes of the declared requirement areas. -/
meta initialize requirementAreaExt : SimplePersistentEnvExtension Name NameSet ←
  registerNameSetExtension `Kukw.requirementAreaExt

/-- The IDs of the declared requirements. -/
meta initialize requirementExt : SimplePersistentEnvExtension Name NameSet ←
  registerNameSetExtension `Kukw.requirementExt

/-- The prefixes of the requirement areas declared in `env`. -/
meta def requirementAreas (env : Environment) : NameSet :=
  requirementAreaExt.getState env

/-- The IDs of the requirements declared in `env`. -/
meta def requirementIds (env : Environment) : NameSet :=
  requirementExt.getState env

/-- Whether `s` is a valid area prefix: an upper-case letter, followed by upper-case letters and digits. -/
meta def isValidAreaPrefix (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isUpper && cs.all fun c => c.isUpper || c.isDigit
  | [] => false

/--
Splits a requirement ID such as `CORE_001` into its area prefix `CORE` and its number `001`.
Returns `none` if the ID does not have this form: the number must be padded with
leading zeros to exactly three digits, or have more digits and no leading zero.
Numbers start at `001`, so `000` is rejected.
-/
meta def splitRequirementId? (s : String) : Option (String × String) :=
  match s.splitOn "_" with
  | [area, number] =>
    if isValidAreaPrefix area && number.all Char.isDigit
        && (number.length == 3 || (number.length > 3 && !number.startsWith "0"))
        && number != "000" then
      some (area, number)
    else
      none
  | _ => none

/--
Declares a requirement area. Its prefix is used in the IDs of its requirements.
The doc comment describes the area.

```lean
/-- The core of Kukw. -/
requirement_area CORE
```
-/
syntax (name := requirementAreaCmd) docComment "requirement_area " ident : command

/--
Declares a clarified requirement. The doc comment is its statement, and the
name is its ID, made of the prefix of a declared area and a number padded with
leading zeros to three digits.

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .none
```
-/
syntax (name := requirementCmd) docComment "requirement " ident Parser.Command.whereStructInst : command

@[command_elab requirementAreaCmd, inherit_doc requirementAreaCmd]
meta def elabRequirementArea : CommandElab := fun stx => do
  let `($doc:docComment requirement_area $area:ident) := stx
    | throwUnsupportedSyntax
  let name := area.getId
  unless name.isAtomic && isValidAreaPrefix name.toString do
    throwErrorAt area "invalid area prefix '{name}': use an upper-case letter followed by upper-case letters and digits, such as CORE"
  if (requirementAreas (← getEnv)).contains name then
    throwErrorAt area "requirement area '{name}' is already declared"
  let description := (← getDocStringText doc).trimAscii.toString
  let declId := mkIdentFrom area (`_root_.Kukw.RequirementArea ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.RequirementArea :=
      { name := $(quote name), description := $(quote description) }))
  modifyEnv (requirementAreaExt.addEntry · name)

@[command_elab requirementCmd, inherit_doc requirementCmd]
meta def elabRequirement : CommandElab := fun stx => do
  let `($doc:docComment requirement $id:ident $body:whereStructInst) := stx
    | throwUnsupportedSyntax
  let `(Parser.Command.whereStructInst| where $[$fields];* $[$whereDecls?:whereDecls]?) := body
    | throwUnsupportedSyntax
  if let some whereDecls := whereDecls? then
    throwErrorAt whereDecls "a requirement does not take local definitions"
  let name := id.getId
  let some (area, _) := (if name.isAtomic then splitRequirementId? name.toString else none)
    | throwErrorAt id "invalid requirement ID '{name}': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000"
  let env ← getEnv
  unless (requirementAreas env).contains (.mkSimple area) do
    throwErrorAt id "requirement area '{area}' is not declared: declare it with `requirement_area {area}`"
  if (requirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is already declared"
  let statement := (← getDocStringText doc).trimAscii.toString
  if statement.isEmpty then
    throwErrorAt doc "a requirement needs its statement in the doc comment"
  let declId := mkIdentFrom id (`_root_ ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.Requirement :=
      { id := $(quote name), statement := $(quote statement), $[$fields],* }))
  modifyEnv (requirementExt.addEntry · name)

end Kukw

end
