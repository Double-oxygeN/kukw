module

public import Lean
public import Kukw.Requirement.Basic
public meta import Kukw.Requirement.Basic

/-!
# Requirements

A requirement area is declared once with `requirement_area`, and a clarified
requirement with `requirement`:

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

The declarations they make are public, with their values exposed. A `module`
file that uses the commands imports this module with `public import`. The data
that the commands record is read with the functions of `Kukw.Requirement.Basic`.
-/

public section

namespace Kukw

open Lean Elab Command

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
The formal level of the requirement declared as `id`, read from the value of its
declaration. Returns `none` if the declaration failed to elaborate, which is
already reported.
-/
meta def evalFormalLevel? (id : Name) : TermElabM (Option FormalLevel) := do
  if (← getConstInfo id).value?.any (·.hasSyntheticSorry) then
    return none
  let level ← Meta.whnfD (mkApp (mkConst ``Requirement.formalLevel) (mkConst id))
  match level.constName? with
  | some ``FormalLevel.none => return some .none
  | some ``FormalLevel.specified => return some .specified
  | some ``FormalLevel.modelChecked => return some .modelChecked
  | some ``FormalLevel.proved => return some .proved
  | _ => throwError "the formal level of requirement '{id}' is not a constant: write it as `.none`, `.specified`, `.modelChecked` or `.proved`"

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
  let some formalLevel ← liftTermElabM <| evalFormalLevel? name
    | return
  modifyEnv (requirementExt.addEntry · (name, formalLevel))

end Kukw

end
