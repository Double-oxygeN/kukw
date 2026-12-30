module

public import Lean
public import Kukw.Requirement.Basic
public import Kukw.TraceLink.Basic
public import Kukw.TraceCommentCheck
public import Kukw.LinkCheck
public import Kukw.MissingLinks

/-!
# Showing requirements for review

What `kukw show-requirements` shows: the requirements of the formal base of a
project whose IDs are given, or all of them, each with its acceptance criteria,
the terms that these refer to, with the declarations of the specs that are linked
to them, the implementation and the tests of the criteria, the links that are
missing, the declarations that formalize the criteria, as the specs write them, and
the words of their propositions, with the terms that they represent and the code that
follows them.

`Kukw.RequirementView.Arguments.parse` reads the arguments of the command,
`selectGiven` and `selectAll` choose the requirements, `entries` collects what
is shown of them, and `render` writes it out as text.

Which links are missing is decided as `kukw check-links` decides it, with
`Kukw.LinkCheck.unlinkedCriteria`, `Kukw.LinkCheck.criteriaWithoutProperty`,
`Kukw.TraceCommentCheck.missingTests` and the functions of `Kukw.MissingLinks`.
-/

public section

namespace Kukw.RequirementView

open Lean
open Kukw.TraceCommentCheck (Comment)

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

-- kukw: follows RequirementView.firstOccurrences
/-- Each element of `ids` once, at the place where it first appears. -/
def firstOccurrences (ids : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  for id in ids do
    unless seen.contains id do
      seen := seen.insert id
      out := out.push id
  return out

-- kukw: follows RequirementView.selectGiven
/--
The requirements that are shown for the IDs `args`, among the IDs `known` of
the declared and withdrawn requirements: each given ID once, in the order in
which it is first given, or, when an ID is not known, the IDs that are not
known, each once, which are reported instead.
-/
def selectGiven (known : NameSet) (args : Array Name) : Except (Array Name) (Array Name) :=
  let unknown := args.filter (!known.contains ·)
  if unknown.isEmpty then .ok (firstOccurrences args) else .error (firstOccurrences unknown)

-- kukw: end
/-- The prefix of the area and the number of the requirement ID `id`, such as `("REQ", 1)` for `REQ_001`. An ID of another form is taken as a prefix with the number 0. -/
def idKey (id : Name) : String × Nat :=
  match splitRequirementId? id.toString with
  | some (area, number) => (area.text, number.toNat!)
  | none => (id.toString, 0)

-- kukw: follows RequirementView.Id.le
/-- Whether the requirement ID `a` comes before `b`, or is `b`: by the prefix of the area, then by the number. -/
def idLe (a b : Name) : Bool :=
  let (areaA, numberA) := idKey a
  let (areaB, numberB) := idKey b
  decide (areaA < areaB) || (areaA == areaB && numberA ≤ numberB)

-- kukw: follows RequirementView.selectAll
/-- The requirements that `--all` shows, among the IDs `ids` of the declared and withdrawn requirements: all of them, in the order of `idLe`. -/
def selectAll (ids : Array Name) : Array Name :=
  (ids.toList.mergeSort idLe).toArray

/-! ## Which links are shown -/

-- kukw: follows RequirementView.specLinks
/-- The links among `links` that link a declaration to the criterion `criterion`, in their order. -/
def specLinks (links : Array TraceLink) (criterion : Name) : Array TraceLink :=
  links.filter (·.criterion == criterion)

-- kukw: follows RequirementView.termLinks
/-- The links among `links` that link a declaration to the term `term`, in their order. -/
def linksOfTerm (links : Array TermLink) (term : Name) : Array TermLink :=
  links.filter (·.term == term)

-- kukw: follows RequirementView.testComments
/-- The well-formed `tests` comments among `comments` that name the criterion `criterion`, with their files, their ranges and the names after `checks`, in their order. -/
def testComments (comments : Array Comment) (criterion : Name) : Array ((String × LinkRange) × Array Name) :=
  comments.filterMap fun c =>
    match c.read with
    | .ok { kind := .tests, references, declarations } =>
      if references.contains criterion then some ((c.loc.file, c.range), declarations) else none
    | _ => none

-- kukw: follows RequirementView.followsComments
/-- The well-formed `follows` comments among `comments` that name a declaration for which `shown` holds, with their files, their ranges and all the names after `follows`, in their order. -/
def followsComments (comments : Array Comment) (shown : Name → Bool) : Array ((String × LinkRange) × Array Name) :=
  comments.filterMap fun c =>
    match c.read with
    | .ok { kind := .follows, declarations, .. } =>
      if declarations.any shown then some ((c.loc.file, c.range), declarations) else none
    | _ => none

-- kukw: follows RequirementView.implementationComments
/-- The comments among `comments` that follow a declaration that shows, for a link among `followable` to the criterion `criterion`, that it is implemented. -/
def implementationComments (followable : Array FollowedDeclarations.Followable) (comments : Array Comment)
    (criterion : Name) : Array ((String × LinkRange) × Array Name) :=
  followsComments comments fun d => followable.any fun f => f.link.criterion == criterion && f.shows.contains d

-- kukw: follows RequirementView.termComments
/-- The comments among `comments` that follow a declaration that one of `links` links to the term `term`. -/
def termComments (links : Array TermLink) (comments : Array Comment) (term : Name) :
    Array ((String × LinkRange) × Array Name) :=
  followsComments comments fun d => (linksOfTerm links term).any (privateToUserName ·.decl == d)

-- kukw: follows RequirementView.words
/-- The words that the claims among the links of `followable` that formalize the criterion `c` write, each once, in the order in which they are first written. A criterion below `modelChecked` has none. -/
def words (followable : Array FollowedDeclarations.Followable) (c : Criterion) : Array Name :=
  firstOccurrences ((followable.filter fun f => !(MissingLinks.claimsOf #[f.link] c).isEmpty).flatMap (·.words))

-- kukw: follows RequirementView.termOf
/-- The term to which one of `links` links the declaration `word`, if there is one. -/
def termOf (links : Array TermLink) (word : Name) : Option Name :=
  (links.find? (privateToUserName ·.decl == word)).map (·.term)

-- kukw: follows RequirementView.wordComments
/-- The comments among `comments` that follow the declaration `word`. -/
def wordComments (comments : Array Comment) (word : Name) : Array ((String × LinkRange) × Array Name) :=
  followsComments comments (· == word)

-- kukw: follows RequirementView.missing
/--
The full names of the criteria among `criteria` that are missing the link that
their level asks for: those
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

-- kukw: end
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
  model, or a declaration linked to a term, as the spec writes it.
  -/
  text : Option String := none
  /--
  Whether `text` is a declaration, of a Veil model or of a term, whose lines keep
  their layout, rather than a proposition or an expression written from some column
  on.
  -/
  isDeclaration : Bool := false
  deriving Repr, BEq, Inhabited

/-- A word of the propositions of a criterion, as it is shown. -/
structure WordEntry where
  /-- The declaration, by its name as a `kukw:` comment writes it. -/
  name : Name
  /-- The term that it represents, as a reference to the term is shown, if there is one. -/
  term : Option String := none
  /-- The comments that follow it, with the names after `follows`. -/
  implementations : Array ((String × LinkRange) × Array Name) := #[]
  deriving Repr, BEq, Inhabited

/-- An acceptance criterion, as it is shown. -/
structure CriterionEntry where
  /-- The criterion. -/
  criterion : Criterion
  /-- The declarations that link to it with `formalizes`. -/
  specs : Array Declaration := #[]
  /-- The well-formed `tests` comments that name it, with the names after `checks`. -/
  tests : Array ((String × LinkRange) × Array Name) := #[]
  /-- The words of the propositions that formalize it. -/
  words : Array WordEntry := #[]
  /-- The comments that follow a declaration that shows that it is implemented, with the names after `follows`. -/
  implementations : Array ((String × LinkRange) × Array Name) := #[]
  /-- Whether it is missing the link that its level asks for: at `proved` with no spec, at `modelChecked` with no property, or at `tested` with no test. -/
  missing : Bool := false
  /-- Whether a spec formalizes it, but no implementation follows a declaration that shows that it is implemented. -/
  unimplemented : Bool := false
  /-- The terms that it refers to and whose declaration none of the propositions that formalize it uses. -/
  unused : Array Name := #[]
  deriving Repr, BEq, Inhabited

/-- A term of the glossary, as it is shown. -/
structure TermEntry where
  /-- The term. -/
  term : GlossaryTerm
  /-- The declaration that is linked to it with `formalizes`, or all of them when there is more than one. -/
  specs : Array Declaration := #[]
  /-- The comments that follow a declaration linked to it, with the names after `follows`. -/
  implementations : Array ((String × LinkRange) × Array Name) := #[]
  /-- The declarations linked to it that no implementation follows. -/
  unfollowed : Array Name := #[]
  /-- Whether no declaration is linked to it, although a criterion at `modelChecked` or `proved` refers to it. -/
  unrepresented : Bool := false
  deriving Repr, Inhabited

/-- A requirement, as it is shown. -/
inductive Entry where
  /--
  A declared requirement, with its criteria, and the terms that its criteria
  refer to, directly or through definitions.
  -/
  | declared (requirement : Requirement) (criteria : Array CriterionEntry) (terms : Array TermEntry := #[])
  /-- A withdrawn requirement, with the reason of its withdrawal. -/
  | withdrawn (withdrawal : WithdrawnRequirement)
  deriving Repr, Inhabited

/-- The declaration `decl` of `env`, as it is shown, with its doc comment, its module, and the text `text`, which is a declaration when `isDeclaration` holds. Lean knows a component of a Veil model by its field. -/
def declaration (env : Environment) (decl : Name) (text : Option String) (isDeclaration : Bool) :
    IO Declaration := do
  let constant := (componentField? env decl).getD decl
  let module := (env.getModuleIdxFor? constant).bind fun idx => env.header.moduleNames[idx.toNat]?
  return { name := privateToUserName decl, doc := ← findDocString? env constant, module, text, isDeclaration }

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
  let followable := FollowedDeclarations.ofLinks env links
  let unimplemented := (MissingLinks.missingImplementations followable criteria comments).map (·.fullName)
  let unfollowed := MissingLinks.unfollowedDeclarations termLinks comments
  let unrepresented := (MissingLinks.unrepresentedTerms glossary termLinks criteria).map (·.1.name)
  let unused := MissingLinks.unusedDeclarations (MissingLinks.signatures env) glossary termLinks criteria links
  let mut shown := #[]
  for id in ids do
    if let some r := requirements.find? (·.id == id) then
      let mut entries := #[]
      let ownCriteria := criteria.filter (·.requirementId == id)
      for c in ownCriteria do
        let specs ← (specLinks links c.fullName).mapM fun link =>
          declaration env link.decl link.text (link.linked matches .modelDeclaration)
        let words := (words followable c).map fun word =>
          { name := word, implementations := wordComments comments word
            term := (termOf termLinks word).map fun name =>
              ((glossary.find? (·.name == name)).map (·.shownName)).getD name.toString : WordEntry }
        entries := entries.push
          { criterion := c, specs, words, tests := testComments comments c.fullName,
            implementations := implementationComments followable comments c.fullName,
            missing := missingNames.contains c.fullName, unimplemented := unimplemented.contains c.fullName
            unused := (unused.filter (·.2.contains c)).map (·.1.name) }
      let terms ← (MissingLinks.reachedTerms glossary (MissingLinks.referencesOf ownCriteria)).mapM fun term => do
        let specs ← (linksOfTerm termLinks term.name).mapM fun link => declaration env link.decl link.text true
        return {
          term, specs, implementations := termComments termLinks comments term.name
          unfollowed := (linksOfTerm unfollowed term.name).map (privateToUserName ·.decl)
          unrepresented := unrepresented.contains term.name : TermEntry }
      shown := shown.push (.declared r entries terms)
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

/-- The line that says that the link `what` is missing, after `indent` spaces. -/
def missingLine (style : Style) (indent : Nat) (what : String) : String :=
  "".pushn ' ' indent ++ s!"{style.boldRed "Missing:"} {style.red what}"

/-- The place of a comment, its file `file` and the first and the last line of its range, and the names after `follows` or `checks`, after the word `word`. -/
def commentText (word file : String) (range : LinkRange) (declarations : Array Name) : String :=
  let names := ", ".intercalate (declarations.map toString).toList
  let place := s!"{file}:{range.first}-{range.last}"
  if declarations.isEmpty then place else s!"{place}; {word} {names}"

/-- The lines that show the comments `comments`, below the label `label`, after `indent` spaces, or none when there are no comments. -/
def commentLines (style : Style) (indent : Nat) (label word : String) (comments : Array ((String × LinkRange) × Array Name)) :
    Array String :=
  if comments.isEmpty then #[] else
    #["".pushn ' ' indent ++ style.bold label] ++
      comments.map fun ((file, range), ds) => "".pushn ' ' (indent + 2) ++ commentText word file range ds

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

/-- The lines that show the word `w`: the term that it represents, and the comments that follow it, or that it has none of these. -/
def WordEntry.lines (style : Style) (indent : Nat) (w : WordEntry) : Array String :=
  let term := match w.term with
    | some term => s!"represents {style.magenta term}"
    | none => style.dim "represents no term"
  let followed := if w.implementations.isEmpty then s!", {style.dim "and no code follows it"}" else ""
  #["".pushn ' ' indent ++ s!"{w.name}: {term}{followed}"] ++
    w.implementations.map fun ((file, range), _) =>
      "".pushn ' ' (indent + 2) ++ s!"followed at {file}:{range.first}-{range.last}"

/-- The lines that show the criterion `e`, with each reference to a term written with `term`. -/
def CriterionEntry.lines (style : Style) (term : Name → String) (e : CriterionEntry) : Array String := Id.run do
  let c := e.criterion
  let mut lines := #[s!"  {style.bold c.fullName.toString}: {c.level.text}"]
  lines := lines ++ indented 4 c.statement
  lines := lines.push s!"    {patternSentence c.pattern style.cyan term}"
  unless e.specs.isEmpty do
    lines := lines.push s!"    {style.bold "Formalized by:"}"
    lines := lines ++ e.specs.flatMap (·.lines style 6)
  unless e.words.isEmpty do
    lines := lines.push s!"    {style.bold "Words of the propositions:"}"
    lines := lines ++ e.words.flatMap (·.lines style 6)
  lines := lines ++ commentLines style 4 "Implemented at:" "follows" e.implementations
  lines := lines ++ commentLines style 4 "Tested at:" "checks" e.tests
  if e.missing then
    let what := match c.level with
      | .proved => "no spec links to it with `formalizes`"
      | .modelChecked => "no property of a Veil model is linked to it inside its model"
      | _ => "no test names it with `tests`"
    lines := lines.push (missingLine style 4 what)
  for t in e.unused do
    lines := lines.push (missingLine style 4 s!"no proposition that formalizes it uses the declaration of {term t}")
  if e.unimplemented then
    lines := lines.push (missingLine style 4 "no implementation follows a predicate, a function or an action of its propositions with `follows`")
  return lines

/--
How a reference to the term `name` is shown among the terms `terms`: with its
display name, or its reference name when it has none, in a color of its own.
-/
def termText (style : Style) (terms : Array GlossaryTerm) (name : Name) : String :=
  style.magenta <| ((terms.find? (·.name == name)).map (·.shownName)).getD name.toString

/-- The lines that show the term of `e`: its reference name, its display name if it has one, its definition, with each reference to a term written with `term`, the declaration that is linked to it, the implementation that follows it, and the links that are missing. -/
def TermEntry.lines (style : Style) (term : Name → String) (e : TermEntry) : Array String :=
  let t := e.term
  let display := match t.display with
    | some display => s!", shown as {style.magenta display}"
    | none => ""
  #[s!"    {style.magenta t.name.toString}{display}"] ++ indented 6 (t.definition.render term) ++
    (if e.specs.isEmpty then #[] else
      #[s!"      {style.bold "Represented by:"}"] ++ e.specs.flatMap (·.lines style 8)) ++
    commentLines style 6 "Implemented at:" "follows" e.implementations ++
    (if e.unrepresented then #[missingLine style 6 "no spec links a declaration to it with `formalizes`"] else #[]) ++
    e.unfollowed.map fun decl => missingLine style 6 s!"no implementation follows {decl} with `follows`"

/-- The lines that show the requirement `e`. -/
def Entry.lines (style : Style) : Entry → Array String
  | .withdrawn w =>
    #[s!"{style.bold w.id.toString}: {style.yellow "withdrawn"}"] ++ indented 2 w.reason
  | .declared r criteria terms => Id.run do
    let term := termText style (terms.map (·.term))
    let levels := [VerificationLevel.proved, .modelChecked, .tested, .untested].map fun level =>
      ((criteria.filter (·.criterion.level == level)).size, level.text)
    let levels := (levels.filter (·.1 > 0)).map fun (n, word) => s!"{n} {word}"
    let missingCount := (criteria.filter (·.missing)).size + (criteria.filter (·.unimplemented)).size +
      (criteria.map (·.unused.size)).sum +
      (terms.filter (·.unrepresented)).size + (terms.map (·.unfollowed.size)).sum
    let missingText := if missingCount > 0 then
        s!"{style.boldRed "Missing links:"} {style.red (toString missingCount)}"
      else s!"{style.bold "Missing links:"} {missingCount}"
    let mut lines := #[s!"{style.bold s!"{r.id}: {r.title}"}",
      s!"  {style.bold "Criteria:"} {if criteria.isEmpty then "none" else ", ".intercalate levels}",
      s!"  {missingText}",
      ""]
    lines := lines ++ indented 2 r.statement
    unless terms.isEmpty do
      lines := lines ++ #["", s!"  {style.bold "Terms:"}"]
      for t in terms do
        lines := lines ++ t.lines style term
    for e in criteria do
      lines := lines.push ""
      lines := lines ++ e.lines style term
    return lines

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
