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

The terms that the criteria use are declared with `glossary_term`, in the module
`Requirements.Glossary`, which the modules of the areas import:

```lean
glossary_term semantic_version where
  display := "Semantic Versioning"
  definition := "the form `MAJOR.MINOR.PATCH` of a version"
```

A slot, or the definition of a later term, refers to a term as
`{semantic_version}`, and the character `{` is written `\{` there.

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

-- kukw: implements REQ_004.accepts_area
/--
Declares a requirement area. Its prefix is used in the IDs of its requirements.
The doc comment describes the area, and must not be empty.

```lean
/-- The core of Kukw. -/
requirement_area CORE
```
-/
syntax (name := requirementAreaCmd) (docComment)? "requirement_area " ident : command

-- kukw: implements REQ_006.accepts_level, REQ_006.rejects_other_level
/--
The verification level of an acceptance criterion, decided for it during
clarification: `untested`, `tested`, `modelChecked` or `proved`.
-/
syntax verificationLevel := &" untested" <|> &" tested" <|> &" modelChecked" <|> &" proved"

-- kukw: implements REQ_007.accepts_reference
/--
A string that may refer to terms of the glossary: `{name}` refers to the term
with the reference name `name`, and `\{` is the character `{`.
-/
syntax termText := interpolatedStr(ident)

-- kukw: implements REQ_007.accepts_term, REQ_007.rejects_other_term
/--
Declares a term of the glossary, in the module `Requirements.Glossary`: its
reference name, optionally the display name with which it is shown, and its
definition, which may refer to terms that are declared before it.

```lean
glossary_term veil_property where
  display := "property of a Veil model"
  definition := "a `safety` or `invariant` declaration of a Veil model"
```

The slots of a criterion refer to it as `{veil_property}`.
-/
syntax (name := glossaryTermCmd) "glossary_term " ident " where"
  ppIndent((ppLine &"display" " := " str)? ppLine &"definition" " := " termText) : command

-- kukw: implements REQ_005.accepts_pattern, REQ_005.rejects_other_pattern
/--
The pattern of EARS of an acceptance criterion: the keywords `where`, `while`,
`when` or `if`, and `shall`, in this order, each followed by the text of its
slot, which may refer to terms of the glossary (`termText`). Every keyword but
`shall` may be left out, and `when` and `if` are not both given.
-/
syntax criterionPattern :=
  ppIndent((ppLine &"where " termText)? (ppLine &"while " termText)?
    (ppLine ((&"when " termText) <|> ("if " termText)))? ppLine &"shall " termText)

-- kukw: implements REQ_003.accepts_criterion, REQ_005.accepts_pattern, REQ_006.accepts_level
/--
An acceptance criterion of a requirement: its statement in the doc comment, its
name, its verification level, and its pattern of EARS.
-/
syntax criterionDecl := (docComment)? &"criterion " ident verificationLevel criterionPattern

-- kukw: implements REQ_003.accepts_criterion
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

-- kukw: implements REQ_002.reason_required, REQ_003.rejects_no_statement, REQ_003.rejects_other_criterion, REQ_004.no_description
/--
The doc comment `doc?` of a command and its text, without the whitespace around
it. The commands take the doc comment as optional in their syntax, so that a
declaration without one is reported with `message` at `ref` instead of failing
to parse. One that is empty or blank is reported with `message` too.
-/
meta def requireDocComment (doc? : Option (TSyntax ``Parser.Command.docComment)) (ref : Syntax)
    (message : MessageData) : CommandElabM (TSyntax ``Parser.Command.docComment × String) := do
  let some doc := doc?
    | throwErrorAt ref message
  let text := (← getDocStringText doc).trimAscii.toString
  if text.isEmpty then
    throwErrorAt doc message
  return (doc, text)

-- kukw: implements REQ_004.accepts_area, REQ_004.rejects_other_prefix, REQ_004.declared_once; follows RequirementIdText.form_of_isAreaPrefix, RequirementIds.area_not_redeclared
@[command_elab requirementAreaCmd, inherit_doc requirementAreaCmd]
meta def elabRequirementArea : CommandElab := fun stx => do
  let `($[$doc?:docComment]? requirement_area $area:ident) := stx
    | throwUnsupportedSyntax
  let name := area.getId
  let some areaPrefix := if name.isAtomic then AreaPrefix.read? name.toString else none
    | throwErrorAt area "invalid area prefix '{name}': use an upper-case letter from A to Z followed by such letters and digits 0 to 9, such as CORE"
  if (requirementAreas (← getEnv)).contains name then
    throwErrorAt area "requirement area '{name}' is already declared"
  let (doc, description) ← requireDocComment doc? area "a requirement area needs its description in the doc comment"
  let declId := mkIdentFrom area (`_root_.Kukw.RequirementArea ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.RequirementArea :=
      { areaPrefix := { text := $(quote areaPrefix.text) }, description := $(quote description) }))
  modifyEnv (requirementAreaExt.addEntry · { areaPrefix, description })

/-- The identifier `stx` as the source writes it, with `«»` if it is written with them, which its name does not keep. -/
meta def writtenIdent (stx : Syntax) : String :=
  match stx with
  | .ident _ rawVal _ _ => rawVal.toString
  | _ => ""

-- kukw: implements REQ_007.unresolved, TRACE_006.unresolved; follows Glossary.resolves_iff
/--
Checks that `name`, written at `stx`, is the reference name of a term of the
glossary that is declared before it, and shows the term there in the editor.
Otherwise it is an error at `stx`, whose message `hint` ends.
-/
meta def resolveTerm (stx : Syntax) (name : Name) (hint : String := "") : CommandElabM Unit := do
  let env ← getEnv
  unless (glossaryTerms env).any (·.name == name) do
    unless env.mainModule == glossaryModule || env.header.moduleNames.contains glossaryModule do
      throwErrorAt stx "'{name}' is not a term of the glossary that is declared before it: this module does not import {glossaryModule}, which declares the terms{hint}"
    throwErrorAt stx "'{name}' is not a term of the glossary that is declared before it: declare it with `glossary_term {name}` in the module {glossaryModule}{hint}"
  liftCoreM <| addConstInfo stx (glossaryNamespace ++ name)

-- kukw: implements REQ_007.accepts_reference, REQ_007.rejects_other_reference
/--
Reads `stx`, a text that may refer to terms, without the whitespace around it.
A reference that is not exactly the reference name of a term that is declared
before it, between `{` and `}`, is an error at its place. The parser skips
whitespace and comments between tokens, so they are found here by the places of
the parts.
-/
meta def readTermText (stx : TSyntax ``termText) : CommandElabM TermText := do
  let args := stx.raw[0].getArgs
  let mut parts := #[]
  for h : i in [0:args.size] do
    let part := args[i]
    if part.isIdent then
      let name := part.getId
      unless isValidTermName (writtenIdent part) do
        throwErrorAt part "'{writtenIdent part}' is not the reference name of a term: a reference is written `\{name}`, with one identifier, without `«»`, that is not the ID of a requirement; write `\\\{` for the character `\{`"
      -- A reference stands between two parts of plain text, which end with `{` and start with `}`.
      unless args[i - 1]!.getTailPos? == part.getPos? && part.getTailPos? == args[i + 1]!.getPos? do
        throwErrorAt part "the reference to '{name}' has whitespace or a comment inside its braces: write `\{{name}}`"
      resolveTerm part name
      parts := parts.push (.term name)
    else
      let some text := part.isInterpolatedStrLit?
        | throwErrorAt part "invalid text"
      parts := parts.push (.text text)
  return ({ parts := parts.toList } : TermText).trim

meta instance : Quote TextPart where
  quote
    | .text text => Syntax.mkCApp ``TextPart.text #[quote text]
    | .term name => Syntax.mkCApp ``TextPart.term #[quote name]

meta instance : Quote TermText where
  quote text := Syntax.mkCApp ``TermText.mk #[quote text.parts]

-- kukw: implements REQ_007.accepts_term, REQ_007.rejects_other_term, REQ_007.in_glossary, REQ_007.declared_once; follows Glossary.declare_of_other_module, Glossary.declare_of_declared
@[command_elab glossaryTermCmd, inherit_doc glossaryTermCmd]
meta def elabGlossaryTerm : CommandElab := fun stx => do
  let `(glossary_term $id:ident where $[display := $display?:str]? definition := $definitionStx:termText) := stx
    | throwUnsupportedSyntax
  let name := id.getId
  unless isValidTermName (writtenIdent id) do
    throwErrorAt id "invalid reference name '{writtenIdent id}': use one identifier, without `«»`, that is not the ID of a requirement, such as `veil_property`"
  let env ← getEnv
  unless env.mainModule == glossaryModule do
    throwErrorAt id "term '{name}' must be declared in the module {glossaryModule}: the glossary is kept in one module"
  if (glossaryTerms env).any (·.name == name) then
    throwErrorAt id "term '{name}' is already declared"
  let display ← display?.mapM fun stx => do
    let text := stx.getString.trimAscii.toString
    if text.isEmpty then
      throwErrorAt stx "the display name of term '{name}' is empty: write it, or leave out `display`"
    return text
  let definition ← readTermText definitionStx
  if definition.parts.isEmpty then
    throwErrorAt definitionStx "the definition of term '{name}' is empty: write what the term means"
  let term : GlossaryTerm := { name, display, definition }
  let declName := glossaryNamespace ++ name
  let declId := mkIdentFrom id (`_root_ ++ declName)
  elabCommand (← `(
    @[expose] public def $declId : Kukw.GlossaryTerm :=
      { name := $(quote name), display := $(quote display), definition := $(quote definition) }))
  -- The definition is shown where the editor shows the doc comment of the term.
  let shown := (glossaryTerms env).foldl (init := ({} : NameMap String)) fun map t => map.insert t.name t.shownName
  liftCoreM <| addDocStringCore declName (definition.render fun n => (shown.find? n).getD n.toString)
  modifyEnv (glossaryExt.addEntry · term)

/-- The names of the fields of `Requirement`, which a criterion does not take as its name. -/
meta def requirementFieldNames : List Name :=
  [`id, `statement, `title, `acceptance]

-- kukw: implements REQ_005.rejects_other_pattern
/--
The text of the slot `stx` of a pattern, written after `keyword`, in the
criterion `name`. A slot that is empty or blank is an error.
-/
meta def readSlot (name : Name) (keyword : String) (stx : TSyntax ``termText) : CommandElabM TermText := do
  let text ← readTermText stx
  if text.parts.isEmpty then
    throwErrorAt stx "the slot after `{keyword}` of criterion '{name}' is empty: write its text"
  return text

-- kukw: implements REQ_005.accepts_pattern
/--
Reads the pattern `stx` of the criterion `name`: the text of each of its slots.
The parser has already checked the keywords and their order.
-/
meta def readPattern (name : Name) (stx : Syntax) : CommandElabM CriterionPattern := do
  -- An optional slot is a node with no argument, or with one node of its keyword and its text.
  let slot? (opt : Syntax) : CommandElabM (Option (String × TermText)) := do
    if opt.getNumArgs == 0 then return none
    let some keyword := opt.find? (·.isAtom) | return none
    let some text := opt.find? (·.isOfKind ``termText) | return none
    let keyword := keyword.getAtomVal.trimAscii.toString
    return some (keyword, ← readSlot name keyword ⟨text⟩)
  let feature := (← slot? stx[0]).map (·.2)
  let state := (← slot? stx[1]).map (·.2)
  let trigger := (← slot? stx[2]).map fun (keyword, text) =>
    if keyword == "if" then CriterionTrigger.unwanted text else .event text
  let response ← readSlot name "shall" ⟨stx[4]⟩
  return { feature, state, trigger, response }

-- kukw: implements REQ_006.accepts_level
/-- The verification level `stx`, as the parser accepted it. -/
meta def readLevel (stx : Syntax) : CommandElabM VerificationLevel := do
  match (stx.find? (·.isAtom)).map (·.getAtomVal.trimAscii.toString) with
  | some "untested" => return .untested
  | some "tested" => return .tested
  | some "modelChecked" => return .modelChecked
  | some "proved" => return .proved
  | _ => throwErrorAt stx "unknown verification level: write `untested`, `tested`, `modelChecked` or `proved`"

-- kukw: implements REQ_003.accepts_criterion, REQ_003.rejects_other_criterion
/--
Reads the criterion `stx` of the requirement `id`, and checks its name, its
statement, its level and its pattern.
-/
meta def readCriterion (id : Name) (stx : Syntax) : CommandElabM (Ident × Criterion) := do
  let nameStx : Ident := ⟨stx[2]⟩
  let name := nameStx.getId
  unless isPlainIdent (writtenIdent nameStx) do
    throwErrorAt nameStx "invalid criterion name '{writtenIdent nameStx}': use one identifier, without `«»`, such as `prints_version`"
  if requirementFieldNames.contains name then
    throwErrorAt nameStx "invalid criterion name '{name}': it is the name of a field of a requirement"
  let (_, text) ← requireDocComment (stx[0].getOptional?.map (⟨·⟩)) nameStx "a criterion needs its statement in the doc comment"
  -- The doc comment is indented in the requirement: its lines are joined without that indentation.
  let lines := (text.splitOn "\n").map (·.trimAscii.toString)
  let statement := "\n".intercalate (lines.filter (!·.isEmpty))
  let level ← readLevel stx[3]
  let pattern ← readPattern name stx[4]
  return (nameStx, { requirementId := id, name, statement, pattern, level })

-- kukw: implements REQ_002.never_redeclared, REQ_003.declared_as, REQ_003.unique_name, REQ_004.rejects_other_id, REQ_004.declared_area; follows RequirementIds.never_redeclared, RequirementIdText.idText_readId, RequirementIds.requirements_see_area
@[command_elab requirementCmd, inherit_doc requirementCmd]
meta def elabRequirement : CommandElab := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let title : StrLit := ⟨stx[6]⟩
  let criterionStxs := if stx[7].getNumArgs == 0 then #[] else stx[7][1].getArgs
  let name := id.getId
  let some (area, _) := (if name.isAtomic then splitRequirementId? name.toString else none)
    | throwErrorAt id "invalid requirement ID '{name}': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000"
  let env ← getEnv
  unless (requirementAreas env).contains area.name do
    throwErrorAt id "requirement area '{area.text}' is not declared: declare it with `requirement_area {area.text}`"
  if (requirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is already declared"
  if (withdrawnRequirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is withdrawn: its ID is never declared again"
  let (doc, statement) ← requireDocComment (stx[0].getOptional?.map (⟨·⟩)) id "a requirement needs its statement in the doc comment"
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

-- kukw: implements REQ_002.accepts_withdrawal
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

-- kukw: implements REQ_002.accepts_withdrawal, REQ_002.in_area_module, REQ_002.declared_area, REQ_002.withdrawn_once, REQ_002.not_declared, REQ_004.rejects_other_id; follows RequirementIds.withdrawals_in_area_module, RequirementIds.withdrawal_area_declared, RequirementIds.withdrawn_once, RequirementIds.never_declared_and_withdrawn, RequirementIdText.idText_readId
@[command_elab withdrawnRequirementCmd, inherit_doc withdrawnRequirementCmd]
meta def elabWithdrawnRequirement : CommandElab := fun stx => do
  let `($[$doc?:docComment]? withdrawn_requirement $id:ident) := stx
    | throwUnsupportedSyntax
  let name := id.getId
  let some (area, _) := (if name.isAtomic then splitRequirementId? name.toString else none)
    | throwErrorAt id "invalid requirement ID '{name}': use an area prefix, an underscore and a number from 001, padded with leading zeros to three digits, such as CORE_001 or CORE_1000"
  let env ← getEnv
  unless (requirementAreas env).contains area.name do
    throwErrorAt id "requirement area '{area.text}' is not declared: declare it with `requirement_area {area.text}`"
  if let some idx := env.getModuleIdxFor? (`Kukw.RequirementArea ++ area.name) then
    throwErrorAt id "requirement '{name}' must be withdrawn in the module that declares its area '{area.text}', {env.header.moduleNames[idx.toNat]!}"
  if (withdrawnRequirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is already withdrawn"
  if (requirementIds env).contains name then
    throwErrorAt id "requirement '{name}' is declared: replace its declaration with the withdrawal"
  let (doc, reason) ← requireDocComment doc? id "a withdrawn requirement needs the reason in the doc comment"
  let declId := mkIdentFrom id (`_root_ ++ name)
  elabCommand (← `(
    $doc:docComment
    @[expose] public def $declId : Kukw.WithdrawnRequirement :=
      { id := $(quote name), reason := $(quote reason) }))
  modifyEnv (withdrawnRequirementExt.addEntry · { id := name, reason })

end Kukw

end
