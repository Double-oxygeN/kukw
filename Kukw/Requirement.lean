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
  formalLevel := .specified
  acceptance
    /-- When `kukw --version` is run, Kukw prints `kukw` followed by its version on standard output. -/
    criterion prints_version tested "the output is at the boundary of the model"
      when "`kukw --version` is run"
      shall "print `kukw` followed by its version on standard output"
    /-- Kukw shows its version in the form of Semantic Versioning. -/
    criterion semantic_version formalized
      shall "show its version in the form of Semantic Versioning"
```

Each criterion is declared as `<ID>.<name>`, such as `CORE_001.prints_version`,
so that specs and tests link to it. When the decided formal level of the
requirement is "specified" or higher, each criterion is marked `formalized` or
`tested` with the reason; when it is "none", no criterion is marked.

Each criterion gives its pattern of EARS after its name and its mark: the
keywords `where` (a feature), `while` (a state), `when` (an event) or `if` (an
unwanted behavior), and `shall` (the response), in this order, each followed by
the text of its slot. Every keyword but `shall` may be left out, and `when` and
`if` are not both given. The doc comment states the criterion as one readable
sentence.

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

/--
The formal level written as `level` in the requirement `id`. It must reduce to
one of the values of `FormalLevel`.
-/
meta def elabFormalLevel (id : Name) (level : Term) : TermElabM FormalLevel := do
  let e ← Term.elabTermEnsuringType level (mkConst ``FormalLevel)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← Meta.whnfD (← instantiateMVars e)
  match e.constName? with
  | some ``FormalLevel.none => return .none
  | some ``FormalLevel.specified => return .specified
  | some ``FormalLevel.modelChecked => return .modelChecked
  | some ``FormalLevel.proved => return .proved
  | _ => throwErrorAt level "the formal level of requirement '{id}' is not a constant: write it as `.none`, `.specified`, `.modelChecked` or `.proved`"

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

-- kukw: implements REQ_003
/--
How an acceptance criterion is verified: `formalized`, when a spec formalizes it,
or `tested` with the reason why it is not formalized.
-/
syntax criterionMark := &" formalized" <|> (&" tested " str)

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

-- kukw: implements REQ_003, REQ_005
/--
An acceptance criterion of a requirement: its statement in the doc comment, its
name, how it is verified, and its pattern of EARS.
-/
syntax criterionDecl := (docComment)? &"criterion " ident (criterionMark)? criterionPattern

-- kukw: implements REQ_003
/--
Declares a clarified requirement. The doc comment is its statement, and the
name is its ID, made of the prefix of a declared area and a number padded with
leading zeros to three digits. It has a short title, the formal level decided
during clarification, and its acceptance criteria, if there are any.

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .specified
  acceptance
    /-- When `kukw --version` is run, Kukw prints `kukw` followed by its version on standard output. -/
    criterion prints_version tested "the output is at the boundary of the model"
      when "`kukw --version` is run"
      shall "print `kukw` followed by its version on standard output"
```

Each criterion is declared as `<ID>.<name>`. When the formal level is "specified"
or higher, each criterion is marked `formalized` or `tested "<reason>"`; when it
is "none", no criterion is marked. The mark is followed by the pattern of EARS
of the criterion (`criterionPattern`).
-/
syntax (name := requirementCmd) (docComment)? "requirement " ident " where"
  ppIndent(ppLine &"title" " := " str ppLine &"formalLevel" " := " term:max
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
  [`id, `statement, `title, `formalLevel, `acceptance]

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

-- kukw: implements REQ_003, REQ_005
/--
Reads the criterion `stx` of the requirement `id`, whose formal level is
`level`, and checks its name, its statement, its mark and its pattern.
-/
meta def readCriterion (id : Name) (level : FormalLevel) (stx : Syntax) : CommandElabM (Ident × Criterion) := do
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
  let markStx := stx[3]
  let mark ← if markStx.getNumArgs == 0 then pure none else
    match markStx[0].find? (·.isOfKind strLitKind) with
    | some reasonStx =>
      let reason := (reasonStx.isStrLit?.getD "").trimAscii.toString
      if reason.isEmpty then
        throwErrorAt reasonStx "a tested criterion needs the reason why it is not formalized"
      pure (some (CriterionMark.tested reason))
    | none => pure (some CriterionMark.formalized)
  match level, mark with
  | .none, some _ =>
    throwErrorAt markStx "criterion '{name}' is marked, but the formal level of requirement '{id}' is `none`: remove the mark"
  | .none, none => pure ()
  | _, none =>
    throwErrorAt nameStx "criterion '{name}' needs a mark: the formal level of requirement '{id}' is not `none`, so mark the criterion `formalized` or `tested \"<reason>\"`"
  | _, some _ => pure ()
  let pattern ← readPattern name stx[4]
  return (nameStx, { requirementId := id, name, statement, pattern, mark })

-- kukw: implements REQ_002, REQ_003, REQ_004, REQ_005; follows RequirementIds.declare
@[command_elab requirementCmd, inherit_doc requirementCmd]
meta def elabRequirement : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let title : StrLit := ⟨stx[6]⟩
  let level : Term := ⟨stx[9]⟩
  let criterionStxs := if stx[10].getNumArgs == 0 then #[] else stx[10][1].getArgs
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
  let formalLevel ← liftTermElabM <| elabFormalLevel name level
  let mut criteria : Array (Ident × Criterion) := #[]
  for criterionStx in criterionStxs do
    let (nameStx, criterion) ← readCriterion name formalLevel criterionStx
    if criteria.any (·.2.name == criterion.name) then
      throwErrorAt nameStx "criterion '{criterion.name}' is already declared in requirement '{name}'"
    criteria := criteria.push (nameStx, criterion)
  let mut criterionIds : Array Ident := #[]
  for (criterionStx, (nameStx, criterion)) in criterionStxs.zip criteria do
    -- `readCriterion` checked that the criterion has a doc comment.
    let criterionDoc : TSyntax ``Parser.Command.docComment := ⟨criterionStx[0][0]⟩
    let criterionId := mkIdentFrom nameStx (`_root_ ++ criterion.fullName)
    let mark : Term ← match criterion.mark with
      | none => `(none)
      | some .formalized => `(some Kukw.CriterionMark.formalized)
      | some (.tested reason) => `(some (Kukw.CriterionMark.tested $(quote reason)))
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
          statement := $(quote criterion.statement), pattern := $pattern, mark := $mark }))
    criterionIds := criterionIds.push criterionId
  let declId := mkIdentFrom id (`_root_ ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.Requirement :=
      { id := $(quote name), statement := $(quote statement), title := $title,
        formalLevel := $level, acceptance := [$criterionIds,*] }))
  modifyEnv (requirementExt.addEntry · (name, formalLevel))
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

-- kukw: implements REQ_002; follows RequirementIds.withdraw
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
  modifyEnv (withdrawnRequirementExt.addEntry · name)

end Kukw

end
