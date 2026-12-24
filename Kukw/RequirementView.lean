module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck
public import Kukw.LinkCheck

/-!
# Showing requirements for review

What `kukw show-requirements` shows: the requirements of the formal base of a
project whose IDs are given, or all of them, each with its acceptance criteria,
the terms that these refer to, with the declarations of the specs that carry
their meaning, the links to the criteria from the specs, the implementation and
the tests, the links that are missing, and the declarations that formalize the
criteria, as the specs write them.

`Kukw.RequirementView.Arguments.parse` reads the arguments of the command,
`selectGiven` and `selectAll` choose the requirements, `entries` collects what
is shown of them, and `render` writes it out as text.

Which links are missing is decided as `kukw check-links` decides it, with
`Kukw.LinkCheck.unlinkedCriteria`, `Kukw.LinkCheck.criteriaWithoutProperty` and
`Kukw.TraceCommentCheck.missingTests`.
-/

public section

namespace Kukw.RequirementView

open Lean
open Kukw.TraceCommentCheck (Comment Location)

/-! ## The arguments -/

/-- The arguments of `kukw show-requirements`. -/
structure Arguments where
  /-- The IDs of the requirements to show, in the order given; empty with `--all`. -/
  ids : Array Name := #[]
  /-- Whether `--all` is given: every requirement is shown. -/
  all : Bool := false
  /-- `some true` with `--color`, `some false` with `--no-color`, and `none` without either. -/
  color : Option Bool := none
  deriving Repr, BEq, Inhabited

-- kukw: implements VIEW_001
/--
Reads the arguments `args` of `kukw show-requirements`: one or more IDs of
requirements, or `--all`, together with at most one of `--color` and
`--no-color`, in any order. An option given more than once counts once.
Returns `none` for arguments of any other form,
such as no ID and no `--all`, `--all` with an ID, both `--color` and
`--no-color`, an area prefix or a criterion.
-/
def Arguments.parse (args : List String) : Option Arguments := do
  let mut parsed : Arguments := {}
  for arg in args do
    match arg with
    | "--all" =>
      parsed := { parsed with all := true }
    | "--color" | "--no-color" =>
      let color := arg == "--color"
      if parsed.color.any (· != color) then none
      parsed := { parsed with color := some color }
    | _ =>
      if (splitRequirementId? arg).isNone then none
      parsed := { parsed with ids := parsed.ids.push (.mkSimple arg) }
  if parsed.all == parsed.ids.isEmpty then some parsed else none

/-! ## Which requirements are shown -/

-- kukw: implements VIEW_001; follows RequirementView.firstOccurrences
/-- Each element of `ids` once, at the place where it first appears. -/
def firstOccurrences (ids : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for id in ids do
    unless seen.contains id do
      seen := seen.insert id
      out := out.push id
  return out

-- kukw: implements VIEW_001; follows RequirementView.selectGiven
/--
The requirements that are shown for the IDs `args`, among the IDs `known` of
the declared and withdrawn requirements: each given ID once, in the order in
which it is first given, or, when an ID is not known, the IDs that are not
known, each once, which are reported instead.
-/
def selectGiven (known : NameSet) (args : Array Name) : Except (Array Name) (Array Name) :=
  let unknown := args.filter (!known.contains ·)
  if unknown.isEmpty then .ok (firstOccurrences args) else .error (firstOccurrences unknown)

/-- The prefix of the area and the number of the requirement ID `id`, such as `("REQ", 1)` for `REQ_001`. An ID of another form is taken as a prefix with the number 0. -/
def idKey (id : Name) : String × Nat :=
  match splitRequirementId? id.toString with
  | some (area, number) => (area, number.toNat!)
  | none => (id.toString, 0)

-- kukw: implements VIEW_001; follows RequirementView.Id.le
/-- Whether the requirement ID `a` comes before `b`, or is `b`: by the prefix of the area, then by the number. -/
def idLe (a b : Name) : Bool :=
  let (areaA, numberA) := idKey a
  let (areaB, numberB) := idKey b
  decide (areaA < areaB) || (areaA == areaB && numberA ≤ numberB)

-- kukw: implements VIEW_001; follows RequirementView.selectAll
/-- The requirements that `--all` shows, among the IDs `ids` of the declared and withdrawn requirements: all of them, in the order of `idLe`. -/
def selectAll (ids : Array Name) : Array Name :=
  (ids.toList.mergeSort idLe).toArray

/-! ## Which links are shown -/

-- kukw: implements VIEW_001; follows RequirementView.specLinks
/-- The links among `links` that link a declaration to the criterion `criterion`, in their order. -/
def specLinks (links : Array TraceLink) (criterion : Name) : Array TraceLink :=
  links.filter (·.criterion == criterion)

-- kukw: implements VIEW_001; follows RequirementView.termLinks
/-- The links among `links` that link a declaration to the term `term`, in their order. -/
def linksOfTerm (links : Array TermLink) (term : Name) : Array TermLink :=
  links.filter (·.term == term)

-- kukw: implements VIEW_001; follows RequirementView.testComments
/-- The well-formed `tests` comments among `comments` that name the criterion `criterion`, with their locations and the names after `checks`, in their order. -/
def testComments (comments : Array Comment) (criterion : Name) : Array (Location × Array Name) :=
  comments.filterMap fun c =>
    match c.read with
    | .ok { kind := .tests, references, declarations } =>
      if references.contains criterion then some (c.loc, declarations) else none
    | _ => none

-- kukw: implements VIEW_001; follows RequirementView.implementationComments
/-- The well-formed `implements` comments among `comments` that name the requirement `id`, with their locations and the names after `follows`, in their order. -/
def implementationComments (comments : Array Comment) (id : Name) : Array (Location × Array Name) :=
  comments.filterMap fun c =>
    match c.read with
    | .ok { kind := .implements, references, declarations } =>
      if references.contains id then some (c.loc, declarations) else none
    | _ => none

-- kukw: implements VIEW_001; follows RequirementView.missing
/--
The full names of the criteria among `criteria` that are missing a link: those
at `proved` that none of `links` links to, those at `modelChecked` to which
none of `links` links a property of a Veil model inside its model, and those at
`tested` that no well-formed `tests` comment among `comments` names, as
`kukw check-links` finds them.
-/
def missing (criteria : Array Criterion) (links : Array TraceLink) (comments : Array Comment) : NameSet :=
  let unlinked := LinkCheck.unlinkedCriteria criteria links
  let withoutProperty := LinkCheck.criteriaWithoutProperty criteria links
  let withoutTest := TraceCommentCheck.missingTests { criteria } comments
  (unlinked ++ withoutProperty ++ withoutTest).foldl (fun set c => set.insert c.fullName) {}

/-! ## Which terms are shown -/

-- kukw: implements VIEW_001; follows RequirementView.shownTerms
/--
The terms among `glossary`, in their order, that `names` refer to, directly or
through the definitions of other terms, each once. In `glossary`, each term
comes after the terms that its definition refers to, so one pass from the last
term to the first finds them all.
-/
def shownTerms (glossary : Array GlossaryTerm) (names : List Name) : Array GlossaryTerm :=
  let (_, shown) := glossary.foldr (init := (names, [])) fun t (needed, shown) =>
    if needed.contains t.name then (needed ++ t.definition.terms, t :: shown) else (needed, shown)
  shown.toArray

/-! ## What is shown -/

/-- A declaration that links to a criterion or to a term with `formalizes`, as it is shown. -/
structure Declaration where
  /-- Its name, without the module of a private declaration. -/
  name : Name
  /-- Its doc comment, if it has one. -/
  doc : Option String := none
  /-- The module that declares it, if it is known. -/
  module : Option Name := none
  /--
  The proposition after `as` of a theorem, the expression of a property of a
  Veil model linked inside its model, or the declaration of an action or
  another declaration of a Veil model whose text Veil keeps, linked inside its
  model, as the spec writes it.
  -/
  text : Option String := none
  /--
  Whether `text` is a declaration of a Veil model, whose lines keep their
  layout, rather than a proposition or an expression written from some column
  on.
  -/
  isDeclaration : Bool := false
  deriving Repr, BEq, Inhabited

/-- An acceptance criterion, as it is shown. -/
structure CriterionEntry where
  /-- The criterion. -/
  criterion : Criterion
  /-- The declarations that link to it with `formalizes`. -/
  specs : Array Declaration := #[]
  /-- The well-formed `tests` comments that name it, with the names after `checks`. -/
  tests : Array (Location × Array Name) := #[]
  /-- Whether it is missing a link: at `proved` with no spec, at `modelChecked` with no property, or at `tested` with no test. -/
  missing : Bool := false
  deriving Repr, BEq, Inhabited

/-- A term of the glossary, as it is shown. -/
structure TermEntry where
  /-- The term. -/
  term : GlossaryTerm
  /-- The declarations that link to it with `formalizes`. -/
  specs : Array Declaration := #[]
  deriving Repr, Inhabited

/-- A requirement, as it is shown. -/
inductive Entry where
  /--
  A declared requirement, with its criteria, the well-formed `implements`
  comments that name it, with the names after `follows`, and the terms that its
  criteria refer to, directly or through definitions.
  -/
  | declared (requirement : Requirement) (criteria : Array CriterionEntry)
      (implementations : Array (Location × Array Name)) (terms : Array TermEntry := #[])
  /-- A withdrawn requirement, with the reason of its withdrawal. -/
  | withdrawn (withdrawal : WithdrawnRequirement)
  deriving Repr, Inhabited

-- kukw: implements VIEW_001
/-- The declaration `decl` of `env`, as it is shown, with its doc comment, its module, and the text `text`, which is a declaration when `isDeclaration` holds. -/
def declaration (env : Environment) (decl : Name) (text : Option String) (isDeclaration : Bool) :
    IO Declaration := do
  let module := (env.getModuleIdxFor? decl).bind fun idx => env.header.moduleNames[idx.toNat]?
  return { name := privateToUserName decl, doc := ← findDocString? env decl, module, text, isDeclaration }

-- kukw: implements VIEW_001
/--
What is shown of the requirements with the IDs `ids`, in this order, among the
requirements of `env`, with the trace link comments `comments` of the
implementation and the tests. An ID that is neither declared nor withdrawn is
left out.
-/
def entries (env : Environment) (ids : Array Name) (comments : Array Comment) : IO (Array Entry) := do
  let requirements := declaredRequirements env
  let withdrawals := withdrawnRequirements env
  let criteria := Kukw.criteria env
  let links := traceLinks env
  let termLinks := Kukw.termLinks env
  let glossary := glossaryTerms env
  let missingNames := missing criteria links comments
  let mut shown := #[]
  for id in ids do
    if let some r := requirements.find? (·.id == id) then
      let mut entries := #[]
      let ownCriteria := criteria.filter (·.requirementId == id)
      for c in ownCriteria do
        let specs ← (specLinks links c.fullName).mapM fun link =>
          declaration env link.decl link.text (!link.hasProposition && link.modelProof.isNone)
        entries := entries.push
          { criterion := c, specs, tests := testComments comments c.fullName,
            missing := missingNames.contains c.fullName }
      let terms ← (shownTerms glossary (ownCriteria.toList.flatMap (·.pattern.slots.flatMap (·.terms)))).mapM
        fun term => do
          let specs ← (linksOfTerm termLinks term.name).mapM fun link => declaration env link.decl link.text true
          return { term, specs : TermEntry }
      shown := shown.push (.declared r entries (implementationComments comments id) terms)
    else if let some w := withdrawals.find? (·.id == id) then
      shown := shown.push (.withdrawn w)
  return shown

/-! ## The text -/

/-- How the text is written: with colors or without. -/
structure Style where
  /-- Whether the text has colors, written as ANSI escape sequences. -/
  color : Bool
  deriving Inhabited

/-- `text` with the ANSI graphic rendition `code` when `style` has colors. -/
def Style.paint (style : Style) (code text : String) : String :=
  if style.color then s!"\x1b[{code}m{text}\x1b[0m" else text

/-- `text` in bold. -/
def Style.bold (style : Style) (text : String) : String := style.paint "1" text

/-- `text` in red, for what is missing. -/
def Style.red (style : Style) (text : String) : String := style.paint "31" text

/-- `text` in yellow, for a withdrawal. -/
def Style.yellow (style : Style) (text : String) : String := style.paint "33" text

/-- `text` dimmed, for the doc comments of linked declarations. -/
def Style.dim (style : Style) (text : String) : String := style.paint "2" text

/-- `text` in cyan, for the keywords of a pattern of EARS and its subject. -/
def Style.cyan (style : Style) (text : String) : String := style.paint "36" text

/-- `text` in magenta, for a term of the glossary. Nothing else is written in this color. -/
def Style.magenta (style : Style) (text : String) : String := style.paint "35" text

/-- `text` in bold and red, for the label of a missing link. -/
def Style.boldRed (style : Style) (text : String) : String := style.paint "1;31" text

/-- Each line of `text`, after `indent` spaces. -/
def indented (indent : Nat) (text : String) : Array String :=
  ((text.splitOn "\n").map fun line => if line.isEmpty then "" else "".pushn ' ' indent ++ line).toArray

/--
The lines of `text`, written in a source from some column on, such as a
proposition after `as`: its first line after `indent` spaces, and its other
lines, without the indentation that they share, after `indent + 2` spaces, so
that they keep their layout relative to each other.
-/
def indentedSource (indent : Nat) (text : String) : Array String :=
  match text.splitOn "\n" with
  | [] => #[]
  | first :: rest =>
    let leading (line : String) : Nat := (line.toList.takeWhile (· == ' ')).length
    let shared := ((rest.filter (!·.trimAscii.isEmpty)).map leading).min?.getD 0
    let rest := rest.map fun line => if line.trimAscii.isEmpty then "" else (line.drop shared).toString
    indented indent first ++ rest.toArray.flatMap (indented (indent + 2))

-- kukw: implements VIEW_001
/-- How a verification level is written, as a criterion gives it. -/
def levelText : VerificationLevel → String
  | .untested => "untested"
  | .tested => "tested"
  | .modelChecked => "modelChecked"
  | .proved => "proved"

-- kukw: implements VIEW_001
/--
The pattern `p` of a criterion, written out as one English sentence: the
clauses of its slots in the order `WHERE`, `WHILE`, `WHEN` or `IF`, then
`THE SYSTEM SHALL`, separated by commas, with `THEN` before
`THE SYSTEM SHALL` after a clause of `IF`, and the text of each slot as
written. The keywords and the subject `THE SYSTEM` are written with `keyword`,
such as in cyan, and each reference to a term with `term`, such as with its
display name.
-/
def patternSentence (p : CriterionPattern) (keyword : String → String := id)
    (term : Name → String := toString) : String :=
  let clause (word : String) (text : TermText) := s!"{keyword word} {text.render term}"
  let trigger := match p.trigger with
    | some (.event text) => [clause "WHEN" text]
    | some (.unwanted text) => [clause "IF" text]
    | none => []
  let clauses := (p.feature.map (clause "WHERE")).toList ++ (p.state.map (clause "WHILE")).toList ++ trigger
  let shall := if p.trigger matches some (.unwanted _) then "THEN THE SYSTEM SHALL" else "THE SYSTEM SHALL"
  ", ".intercalate (clauses ++ [clause shall p.response])

/-- The place of a comment and the names after `follows` or `checks`, after the word `word`. -/
def commentText (word : String) (loc : Location) (declarations : Array Name) : String :=
  let names := ", ".intercalate (declarations.map toString).toList
  if declarations.isEmpty then s!"{loc.file}:{loc.line}" else s!"{loc.file}:{loc.line}; {word} {names}"

-- kukw: implements VIEW_001
/-- The lines that show the linked declaration `d`, after `indent` spaces: its name and its module, its doc comment, and its text. -/
def Declaration.lines (style : Style) (indent : Nat) (d : Declaration) : Array String := Id.run do
  let module := match d.module with
    | some m => s!", in {m}"
    | none => ""
  let mut lines := indented indent s!"{d.name}{module}"
  if let some doc := d.doc then
    lines := lines ++ (indented (indent + 2) doc.trimAscii.toString).map style.dim
  if let some text := d.text then
    lines := lines ++ if d.isDeclaration then indented (indent + 2) text else indentedSource (indent + 2) text
  return lines

-- kukw: implements VIEW_001
/-- The lines that show the criterion `e`, with each reference to a term written with `term`. -/
def CriterionEntry.lines (style : Style) (term : Name → String) (e : CriterionEntry) : Array String := Id.run do
  let c := e.criterion
  let mut lines := #[s!"  {style.bold c.fullName.toString}: {levelText c.level}"]
  lines := lines ++ indented 4 c.statement
  lines := lines.push s!"    {patternSentence c.pattern style.cyan term}"
  unless e.specs.isEmpty do
    lines := lines.push s!"    {style.bold "Formalized by:"}"
    lines := lines ++ e.specs.flatMap (·.lines style 6)
  unless e.tests.isEmpty do
    lines := lines.push s!"    {style.bold "Tested at:"}"
    for (loc, ds) in e.tests do
      lines := lines.push s!"      {commentText "checks" loc ds}"
  if e.missing then
    let what := match c.level with
      | .proved => "no spec links to it with `formalizes`"
      | .modelChecked => "no property of a Veil model is linked to it inside its model"
      | _ => "no test names it with `tests`"
    lines := lines.push s!"    {style.boldRed "Missing:"} {style.red what}"
  return lines

-- kukw: implements VIEW_001
/--
How a reference to the term `name` is shown among the terms `terms`: with its
display name, or its reference name when it has none, in a color of its own.
-/
def termText (style : Style) (terms : Array GlossaryTerm) (name : Name) : String :=
  style.magenta <| ((terms.find? (·.name == name)).map (·.shownName)).getD name.toString

-- kukw: implements VIEW_001
/-- The lines that show the term of `e`: its reference name, its display name if it has one, its definition, with each reference to a term written with `term`, and the declarations that are linked to it. -/
def TermEntry.lines (style : Style) (term : Name → String) (e : TermEntry) : Array String :=
  let t := e.term
  let display := match t.display with
    | some display => s!", shown as {style.magenta display}"
    | none => ""
  #[s!"    {style.magenta t.name.toString}{display}"] ++ indented 6 (t.definition.render term) ++
    if e.specs.isEmpty then #[] else
      #[s!"      {style.bold "Carried by:"}"] ++ e.specs.flatMap (·.lines style 8)

-- kukw: implements VIEW_001
/-- The lines that show the requirement `e`. -/
def Entry.lines (style : Style) : Entry → Array String
  | .withdrawn w =>
    #[s!"{style.bold w.id.toString}: {style.yellow "withdrawn"}"] ++ indented 2 w.reason
  | .declared r criteria implementations terms => Id.run do
    let term := termText style (terms.map (·.term))
    let levels := [VerificationLevel.proved, .modelChecked, .tested, .untested].map fun level =>
      ((criteria.filter (·.criterion.level == level)).size, levelText level)
    let levels := (levels.filter (·.1 > 0)).map fun (n, word) => s!"{n} {word}"
    let missingCount := (criteria.filter (·.missing)).size
    let missingText := if missingCount > 0 then
        s!"{style.boldRed "Missing links:"} {style.red (toString missingCount)}"
      else s!"{style.bold "Missing links:"} {missingCount}"
    let mut lines := #[s!"{style.bold s!"{r.id}: {r.title}"}",
      s!"  {style.bold "Criteria:"} {if criteria.isEmpty then "none" else ", ".intercalate levels}",
      s!"  {missingText}",
      ""]
    lines := lines ++ indented 2 r.statement
    lines := lines.push ""
    unless terms.isEmpty do
      lines := lines.push s!"  {style.bold "Terms:"}"
      for t in terms do
        lines := lines ++ t.lines style term
      lines := lines.push ""
    if implementations.isEmpty then
      lines := lines.push s!"  {style.bold "Implemented at:"} nothing"
    else
      lines := lines.push s!"  {style.bold "Implemented at:"}"
      for (loc, ds) in implementations do
        lines := lines.push s!"    {commentText "follows" loc ds}"
    for e in criteria do
      lines := lines.push ""
      lines := lines ++ e.lines style term
    return lines

-- kukw: implements VIEW_001, PROJ_002
/--
The text that `kukw show-requirements` prints for the requirements `shown`, with
colors when `color` holds. `commentsRead` is false when `code` in
`kukw.config.toml` is missing or empty, so that no comments were read; the
text then says so first. Lines are not wrapped.
-/
def render (color : Bool) (commentsRead : Bool) (shown : Array Entry) : String :=
  let style : Style := { color }
  let header := if commentsRead then #[] else
    #["Read no trace link comments, because kukw.config.toml sets no `code`.", ""]
  let blocks := shown.map (·.lines style)
  let body := blocks.foldl (init := #[]) fun lines block =>
    (if lines.isEmpty then lines else lines.push "") ++ block
  "\n".intercalate (header ++ body).toList ++ "\n"

end Kukw.RequirementView

end
