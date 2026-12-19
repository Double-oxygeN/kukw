module

public import Lean
public import Kukw.Requirement.Basic
public meta import Kukw.Requirement.Basic

/-!
# Requirements

A requirement area is declared once with `requirement_area`, and a clarified
requirement with `requirement`, with its acceptance criteria:

```lean
/-- The core of Kukw. -/
requirement_area CORE

/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  acceptance
    /-- `kukw --version` prints the version of Kukw. -/
    criterion prints_version tested
      when "`kukw --version` is run"
      shall "print `kukw` followed by its version on standard output"
    /-- The version follows Semantic Versioning. -/
    criterion semantic_version proved
      shall "show its version in the form of Semantic Versioning"
```

Each criterion is declared as `<ID>.<name>`, such as `CORE_001.prints_version`,
so that specs and tests link to it. Right after its name, each criterion gives
the verification level decided for it during clarification: `untested`,
`tested`, `modelChecked` or `proved`. A requirement has no level of its own.

Each criterion gives its pattern of EARS after its name and its level: the
keywords `where` (a feature), `while` (a state), `when` (an event) or `if` (an
unwanted behavior), and `shall` (the response), in this order, each followed by
the text of its slot. Every keyword but `shall` may be left out, and `when` and
`if` are not both given. The doc comment summarizes the criterion in readable
text.

A clarified requirement is withdrawn with `withdrawn_requirement`, which replaces
its declaration and keeps its ID, so that the ID is never declared again:

```lean
/-- Replaced by CORE_005, which covers both cases. -/
withdrawn_requirement CORE_002
```

The declarations they make are public, with their values exposed. A `module`
file that uses the commands imports this module with `public import`. The data
that the commands record is read with the functions of `Kukw.Requirement.Basic`.
-/

public section

namespace Kukw

open Lean Elab Command

-- kukw: implements REQ_004
/--
Declares a requirement area. Its prefix is used in the IDs of its requirements.
The doc comment describes the area, and must not be empty.

```lean
/-- The core of Kukw. -/
requirement_area CORE
```
-/
syntax (name := requirementAreaCmd) (docComment)? "requirement_area " ident : command

-- kukw: implements REQ_006
/--
The verification level of an acceptance criterion, decided for it during
clarification: `untested`, `tested`, `modelChecked` or `proved`.
-/
syntax verificationLevel := &" untested" <|> &" tested" <|> &" modelChecked" <|> &" proved"

-- kukw: implements REQ_005
/--
The pattern of EARS of an acceptance criterion: the keywords `where`, `while`,
`when` or `if`, and `shall`, in this order, each followed by the text of its
slot. Every keyword but `shall` may be left out, and `when` and `if` are not
both given.
-/
syntax criterionPattern :=
  ppIndent((ppLine &"where " str)? (ppLine &"while " str)? (ppLine ((&"when " str) <|> ("if " str)))?
    ppLine &"shall " str)

-- kukw: implements REQ_003, REQ_005, REQ_006
/--
An acceptance criterion of a requirement: its statement in the doc comment, its
name, its verification level, and its pattern of EARS.
-/
syntax criterionDecl := (docComment)? &"criterion " ident verificationLevel criterionPattern

-- kukw: implements REQ_003
/--
Declares a clarified requirement. The doc comment is its statement, and the
name is its ID, made of the prefix of a declared area and a number padded with
leading zeros to three digits. It has a short title and its acceptance
criteria, if there are any.

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  acceptance
    /-- `kukw --version` prints the version of Kukw. -/
    criterion prints_version tested
      when "`kukw --version` is run"
      shall "print `kukw` followed by its version on standard output"
```

Each criterion is declared as `<ID>.<name>`, and gives its verification level
right after its name (`verificationLevel`), followed by its pattern of EARS
(`criterionPattern`).
-/
syntax (name := requirementCmd) (docComment)? "requirement " ident " where"
  ppIndent(ppLine &"title" " := " str
    (ppLine &"acceptance" ppIndent((ppLine atomic(criterionDecl))+))?) : command

-- kukw: implements REQ_002, REQ_003
/--
The doc comment `doc?` of a command and its text. The commands take the doc
comment as optional in their syntax, so that a declaration without one is
reported with `message` at `ref` instead of failing to parse.
-/
meta def requireDocComment (doc? : Option (TSyntax ``Parser.Command.docComment)) (ref : Syntax)
    (message : MessageData) : CommandElabM (TSyntax ``Parser.Command.docComment × String) := do
  let some doc := doc?
    | throwErrorAt ref message
  return (doc, ← getDocStringText doc)

-- kukw: implements REQ_004; follows RequirementIds.declare_area
@[command_elab requirementAreaCmd, inherit_doc requirementAreaCmd]
meta def elabRequirementArea : CommandElab := fun stx => do
  let `($[$doc?:docComment]? requirement_area $area:ident) := stx
    | throwUnsupportedSyntax
  let name := area.getId
  unless name.isAtomic && isValidAreaPrefix name.toString do
    throwErrorAt area "invalid area prefix '{name}': use an upper-case letter from A to Z followed by such letters and digits 0 to 9, such as CORE"
  if (requirementAreas (← getEnv)).contains name then
    throwErrorAt area "requirement area '{name}' is already declared"
  let message := "a requirement area needs its description in the doc comment"
  let (doc, text) ← requireDocComment doc? area message
  let description := text.trimAscii.toString
  if description.isEmpty then
    throwErrorAt doc message
  let declId := mkIdentFrom area (`_root_.Kukw.RequirementArea ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.RequirementArea :=
      { name := $(quote name), description := $(quote description) }))
  modifyEnv (requirementAreaExt.addEntry · { name, description })

/-- The names of the fields of `Requirement`, which a criterion does not take as its name. -/
meta def requirementFieldNames : List Name :=
  [`id, `statement, `title, `acceptance]

-- kukw: implements REQ_005
/--
The text of the slot `stx` of a pattern, written after `keyword`, in the
criterion `name`. A slot that is empty or blank is an error.
-/
meta def readSlot (name : Name) (keyword : String) (stx : Syntax) : CommandElabM String := do
  let text := (stx.isStrLit?.getD "").trimAscii.toString
  if text.isEmpty then
    throwErrorAt stx "the slot after `{keyword}` of criterion '{name}' is empty: write its text"
  return text

-- kukw: implements REQ_005
/--
Reads the pattern `stx` of the criterion `name`: the text of each of its slots.
The parser has already checked the keywords and their order.
-/
meta def readPattern (name : Name) (stx : Syntax) : CommandElabM CriterionPattern := do
  -- An optional slot is a node with no argument, or with one node of its keyword and its text.
  let slot? (opt : Syntax) : CommandElabM (Option (String × String)) := do
    if opt.getNumArgs == 0 then return none
    let some keyword := opt.find? (·.isAtom) | return none
    let some text := opt.find? (·.isOfKind strLitKind) | return none
    let keyword := keyword.getAtomVal.trimAscii.toString
    return some (keyword, ← readSlot name keyword text)
  let feature := (← slot? stx[0]).map (·.2)
  let state := (← slot? stx[1]).map (·.2)
  let trigger := (← slot? stx[2]).map fun (keyword, text) =>
    if keyword == "if" then CriterionTrigger.unwanted text else .event text
  let response ← readSlot name "shall" stx[4]
  return { feature, state, trigger, response }

-- kukw: implements REQ_006
/-- The verification level `stx`, as the parser accepted it. -/
meta def readLevel (stx : Syntax) : CommandElabM VerificationLevel := do
  match (stx.find? (·.isAtom)).map (·.getAtomVal.trimAscii.toString) with
  | some "untested" => return .untested
  | some "tested" => return .tested
  | some "modelChecked" => return .modelChecked
  | some "proved" => return .proved
  | _ => throwErrorAt stx "unknown verification level: write `untested`, `tested`, `modelChecked` or `proved`"

-- kukw: implements REQ_003, REQ_005, REQ_006
/--
Reads the criterion `stx` of the requirement `id`, and checks its name, its
statement, its level and its pattern.
-/
meta def readCriterion (id : Name) (stx : Syntax) : CommandElabM (Ident × Criterion) := do
  let nameStx : Ident := ⟨stx[2]⟩
  let name := nameStx.getId
  unless name.isAtomic do
    throwErrorAt nameStx "invalid criterion name '{name}': the name of a criterion is one identifier, such as `prints_version`"
  if requirementFieldNames.contains name then
    throwErrorAt nameStx "invalid criterion name '{name}': it is the name of a field of a requirement"
  let message := "a criterion needs its statement in the doc comment"
  let (doc, text) ← requireDocComment (stx[0].getOptional?.map (⟨·⟩)) nameStx message
  -- The doc comment is indented in the requirement: its lines are joined without that indentation.
  let lines := (text.splitOn "\n").map (·.trimAscii.toString)
  let statement := "\n".intercalate (lines.filter (!·.isEmpty))
  if statement.isEmpty then
    throwErrorAt doc message
  let level ← readLevel stx[3]
  let pattern ← readPattern name stx[4]
  return (nameStx, { requirementId := id, name, statement, pattern, level })

-- kukw: implements REQ_002, REQ_003, REQ_004, REQ_005, REQ_006, VIEW_001; follows RequirementIds.declare
@[command_elab requirementCmd, inherit_doc requirementCmd]
meta def elabRequirement : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let title : StrLit := ⟨stx[6]⟩
  let criterionStxs := if stx[7].getNumArgs == 0 then #[] else stx[7][1].getArgs
  let name := id.getId
  let some (area, _) := (if name.isAtomic then splitRequirementId? name.toString else none)
    | throwErrorAt id "invalid requirement ID '{name}': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000"
  let env ← getEnv
  unless (requirementAreas env).contains (.mkSimple area) do
    throwErrorAt id "requirement area '{area}' is not declared: declare it with `requirement_area {area}`"
  if (requirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is already declared"
  if (withdrawnRequirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is withdrawn: its ID is never declared again"
  let message := "a requirement needs its statement in the doc comment"
  let (doc, text) ← requireDocComment (stx[0].getOptional?.map (⟨·⟩)) id message
  let statement := text.trimAscii.toString
  if statement.isEmpty then
    throwErrorAt doc message
  let mut criteria : Array (Ident × Criterion) := #[]
  for criterionStx in criterionStxs do
    let (nameStx, criterion) ← readCriterion name criterionStx
    if criteria.any (·.2.name == criterion.name) then
      throwErrorAt nameStx "criterion '{criterion.name}' is already declared in requirement '{name}'"
    criteria := criteria.push (nameStx, criterion)
  let mut criterionIds : Array Ident := #[]
  for (criterionStx, (nameStx, criterion)) in criterionStxs.zip criteria do
    -- `readCriterion` checked that the criterion has a doc comment.
    let criterionDoc : TSyntax ``Parser.Command.docComment := ⟨criterionStx[0][0]⟩
    let criterionId := mkIdentFrom nameStx (`_root_ ++ criterion.fullName)
    let level : Term ← match criterion.level with
      | .untested => `(Kukw.VerificationLevel.untested)
      | .tested => `(Kukw.VerificationLevel.tested)
      | .modelChecked => `(Kukw.VerificationLevel.modelChecked)
      | .proved => `(Kukw.VerificationLevel.proved)
    let trigger : Term ← match criterion.pattern.trigger with
      | none => `(none)
      | some (.event text) => `(some (Kukw.CriterionTrigger.event $(quote text)))
      | some (.unwanted text) => `(some (Kukw.CriterionTrigger.unwanted $(quote text)))
    let pattern : Term ← `(
      { feature := $(quote criterion.pattern.feature), state := $(quote criterion.pattern.state),
        trigger := $trigger, response := $(quote criterion.pattern.response) : Kukw.CriterionPattern })
    elabCommand (← `(
      $criterionDoc:docComment
      @[expose] public def $criterionId : Kukw.Criterion :=
        { requirementId := $(quote name), name := $(quote criterion.name),
          statement := $(quote criterion.statement), pattern := $pattern, level := $level }))
    criterionIds := criterionIds.push criterionId
  let declId := mkIdentFrom id (`_root_ ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.Requirement :=
      { id := $(quote name), statement := $(quote statement), title := $title,
        acceptance := [$criterionIds,*] }))
  modifyEnv (requirementExt.addEntry · { id := name, statement, title := title.getString })
  for (_, criterion) in criteria do
    modifyEnv (criterionExt.addEntry · criterion)

-- kukw: implements REQ_002
/--
Withdraws a clarified requirement. It replaces the declaration of the
requirement, in the module that declares its area, and its doc comment gives
the reason. The ID stays recorded: a requirement with this ID is never declared
again, and `formalizes` does not link to it. A withdrawal is never removed.

```lean
/-- Replaced by CORE_005, which covers both cases. -/
withdrawn_requirement CORE_002
```
-/
syntax (name := withdrawnRequirementCmd) (docComment)? "withdrawn_requirement " ident : command

-- kukw: implements REQ_002, VIEW_001; follows RequirementIds.withdraw
@[command_elab withdrawnRequirementCmd, inherit_doc withdrawnRequirementCmd]
meta def elabWithdrawnRequirement : CommandElab := fun stx => do
  let `($[$doc?:docComment]? withdrawn_requirement $id:ident) := stx
    | throwUnsupportedSyntax
  let name := id.getId
  let some (area, _) := (if name.isAtomic then splitRequirementId? name.toString else none)
    | throwErrorAt id "invalid requirement ID '{name}': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000"
  let env ← getEnv
  unless (requirementAreas env).contains (.mkSimple area) do
    throwErrorAt id "requirement area '{area}' is not declared: declare it with `requirement_area {area}`"
  if let some idx := env.getModuleIdxFor? (`Kukw.RequirementArea ++ .mkSimple area) then
    throwErrorAt id "requirement '{name}' must be withdrawn in the module that declares its area '{area}', {env.header.moduleNames[idx.toNat]!}"
  if (withdrawnRequirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is already withdrawn"
  if (requirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is declared: replace its declaration with the withdrawal"
  let message := "a withdrawn requirement needs the reason in the doc comment"
  let (doc, text) ← requireDocComment doc? id message
  let reason := text.trimAscii.toString
  if reason.isEmpty then
    throwErrorAt doc message
  let declId := mkIdentFrom id (`_root_ ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.WithdrawnRequirement :=
      { id := $(quote name), reason := $(quote reason) }))
  modifyEnv (withdrawnRequirementExt.addEntry · { id := name, reason })

end Kukw

end
