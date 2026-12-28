module

public import Lean

/-!
# Requirements: data

The structures of requirements, their acceptance criteria, requirement areas,
withdrawals and the terms of the glossary, the forms of requirement IDs and of
the reference names of terms, and the environment extensions that record which
of them are declared. The commands that declare them are in
`Kukw.Requirement`.

The extensions and the functions that read them are not `meta`, so that a
program such as the `kukw` command can read them from an imported environment.
The functions read the entries of each module, so they also work in an
environment imported without loading the states of its extensions.
-/

public section

namespace Kukw

open Lean

-- kukw: implements verification_level; follows VerificationLevels.Level
/--
The verification level of an acceptance criterion, decided for it during
clarification: how strongly the criterion is guaranteed. The levels are ordered
from `untested` to `proved`.
-/
inductive VerificationLevel where
  /-- Clarified, and not tested. -/
  | untested
  /-- Tests check the criterion. -/
  | tested
  /-- Properties of a Veil model formalize the criterion, and model checking checks them. -/
  | modelChecked
  /-- A spec formalizes the criterion, and its proofs are complete. -/
  | proved
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements area_prefix; follows RequirementIdText.AreaPrefix
/--
The prefix of the IDs of the requirements of an area, such as `CORE`, as
`AreaPrefix.read?` reads it.
-/
structure AreaPrefix where
  /-- The prefix as text. -/
  text : String
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements REQ_004.accepts_prefix, REQ_004.rejects_other_prefix; follows RequirementIdText.isAreaPrefix
/-- The prefix of an area written as `s`: an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`. `none` for any other text. -/
def AreaPrefix.read? (s : String) : Option AreaPrefix :=
  match s.toList with
  | c :: cs => if c.isUpper && cs.all fun c => c.isUpper || c.isDigit then some { text := s } else none
  | [] => none

/-- The prefix as a name, by which the areas are found. -/
def AreaPrefix.name (p : AreaPrefix) : Name :=
  .mkSimple p.text

-- kukw: implements area; follows RequirementIds.Area
/--
A requirement area. It is declared with the `requirement_area` command, as
`Kukw.RequirementArea.<prefix>`, so that Lean rejects an area that is declared
in two modules when both are imported.
-/
structure RequirementArea where
  /-- The prefix of the IDs of the requirements of the area, such as `CORE`. -/
  areaPrefix : AreaPrefix
  /-- What the area covers. It is the doc comment of the declaration. -/
  description : String
  deriving Repr, Inhabited

/-- The prefix of the area as a name. -/
def RequirementArea.name (area : RequirementArea) : Name :=
  area.areaPrefix.name

-- kukw: implements REQ_007.accepts_reference, REQ_007.readable
/-- A part of a text that may refer to terms of the glossary. -/
inductive TextPart where
  /-- Plain text, as it is read: `\{` in the source is `{` here. -/
  | text (text : String)
  /-- A reference to a term, written `{name}`, with the reference name of the term. -/
  | term (name : Name)
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements REQ_007.accepts_reference, REQ_007.readable
/--
A text that may refer to terms of the glossary: a slot of a criterion, or the
definition of a term. A string is taken as a text without references.
-/
structure TermText where
  /-- The parts of the text, in order. -/
  parts : List TextPart
  deriving Repr, DecidableEq, Inhabited

instance : Coe String TermText where
  coe text := { parts := [.text text] }

/-- The reference names of the terms that the text refers to, in order, each as often as it is referred to. -/
def TermText.terms (t : TermText) : List Name :=
  t.parts.filterMap fun
    | .text _ => none
    | .term name => some name

/-- The text, with each reference to a term written with `term`. -/
def TermText.render (t : TermText) (term : Name → String) : String :=
  String.join <| t.parts.map fun
    | .text text => text
    | .term name => term name

-- kukw: implements blank
/-- The text without whitespace at its start and at its end. It has no parts when it was empty or only whitespace. -/
def TermText.trim (t : TermText) : TermText :=
  let trimStart : List TextPart → List TextPart
    | .text text :: rest => .text text.trimAsciiStart.toString :: rest
    | parts => parts
  let trimEnd (parts : List TextPart) : List TextPart :=
    match parts.reverse with
    | .text text :: rest => (.text text.trimAsciiEnd.toString :: rest).reverse
    | _ => parts
  { parts := (trimEnd (trimStart t.parts)).filter (· != .text "") }

-- kukw: implements ears_pattern
/--
The condition of a pattern of EARS that comes right before its response: an
event, written after `when`, or an unwanted behavior, written after `if`. A
pattern has at most one of them.
-/
inductive CriterionTrigger where
  /-- An event, written after `when`: the pattern is event-driven. -/
  | event (text : TermText)
  /-- An unwanted behavior, written after `if`: the pattern is about unwanted behavior. -/
  | unwanted (text : TermText)
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements ears_pattern
/--
The pattern of EARS of an acceptance criterion: the text of each of its slots,
in any language, as written after its keyword, with its references to terms. A
pattern with a response alone is ubiquitous. There is no slot for the system:
the response is what the system whose requirement it is does.
-/
structure CriterionPattern where
  /-- The feature, written after `where`, if the pattern has one. -/
  feature : Option TermText := none
  /-- The state, written after `while`, if the pattern has one. -/
  state : Option TermText := none
  /-- The event or the unwanted behavior, written after `when` or `if`, if the pattern has one. -/
  trigger : Option CriterionTrigger := none
  /-- What the system does, written after `shall`. -/
  response : TermText
  deriving Repr, DecidableEq, Inhabited

/-- The texts of the slots of the pattern, in the order of its keywords. -/
def CriterionPattern.slots (p : CriterionPattern) : List TermText :=
  let trigger := match p.trigger with
    | some (.event text) | some (.unwanted text) => [text]
    | none => []
  p.feature.toList ++ p.state.toList ++ trigger ++ [p.response]

-- kukw: implements REQ_003.readable, REQ_005.readable, REQ_006.readable
/--
An acceptance criterion of a requirement. It is declared in the `acceptance`
section of the `requirement` command, as `<ID>.<name>`, such as
`CORE_001.prints_version`, so that links can name it.
-/
structure Criterion where
  /-- The ID of the requirement, such as `CORE_001`. -/
  requirementId : Name
  /-- The name of the criterion within its requirement, such as `prints_version`. -/
  name : Name
  /-- What the criterion states, in natural language. It is the doc comment of the criterion. -/
  statement : String
  /-- The pattern of EARS of the criterion, with the text of each of its slots. -/
  pattern : CriterionPattern
  /-- The verification level decided for the criterion during clarification. -/
  level : VerificationLevel
  deriving Repr, DecidableEq, Inhabited

/-- The full name of the criterion, `<ID>.<name>`, which links use. -/
def Criterion.fullName (c : Criterion) : Name :=
  c.requirementId ++ c.name

/-- A clarified requirement. It is declared with the `requirement` command. -/
structure Requirement where
  /-- The stable ID, such as `CORE_001`. It is the name of the declaration. -/
  id : Name
  /-- The statement of the requirement, in natural language. It is the doc comment of the declaration. -/
  statement : String
  /-- A short title. -/
  title : String
  /-- The acceptance criteria: how to tell that the requirement is met. -/
  acceptance : List Criterion := []
  deriving Repr, Inhabited

-- kukw: implements VIEW_001.withdrawn
/--
A withdrawn requirement. It is declared with the `withdrawn_requirement` command
in the module of its area, in place of the requirement, so that its ID stays
recorded and is never declared again.
-/
structure WithdrawnRequirement where
  /-- The ID of the requirement, such as `CORE_002`. It is the name of the declaration. -/
  id : Name
  /-- Why the requirement was withdrawn. It is the doc comment of the declaration. -/
  reason : String
  deriving Repr, Inhabited

-- kukw: implements REQ_007.readable
/--
A term of the glossary. It is declared with the `glossary_term` command, as
`Kukw.Glossary.<name>`, a namespace of its own, so that no other declaration is
taken for a term.
-/
structure GlossaryTerm where
  /-- The reference name, such as `veil_property`, which references and links use. -/
  name : Name
  /-- The display name, such as "property of a Veil model", if the term has one. -/
  display : Option String := none
  /-- What the term means, as a user of the system observes it. -/
  definition : TermText
  deriving Repr, DecidableEq, Inhabited

/-- How the term is shown where a text refers to it: its display name, or its reference name when it has none. -/
def GlossaryTerm.shownName (t : GlossaryTerm) : String :=
  t.display.getD t.name.toString

-- kukw: implements CHECK_001.checked_declarations; follows FormalBases.isOwnModule
/-- Whether the module `module` belongs to the formal base: it is `Requirements` or `Specs`, or its name starts with one of them. -/
def isFormalBaseModule (module : Name) : Bool :=
  (`Requirements).isPrefixOf module || (`Specs).isPrefixOf module

-- kukw: implements REQ_007.in_glossary; follows Glossary.glossaryModule
/-- The module that declares the terms, the only one that may. -/
def glossaryModule : Name := `Requirements.Glossary

-- kukw: end

/-- The namespace that the declarations of the terms are in. -/
def glossaryNamespace : Name := `Kukw.Glossary

-- kukw: implements REQ_004.accepts_id, REQ_004.rejects_other_id; follows RequirementIdText.readId
/--
Splits a requirement ID such as `CORE_001` into its area prefix `CORE` and its number `001`.
Returns `none` if the ID does not have this form: the number must be padded with
leading zeros to exactly three digits, or have more digits and no leading zero.
Numbers start at `001`, so `000` is rejected.
-/
def splitRequirementId? (s : String) : Option (AreaPrefix × String) :=
  match s.splitOn "_" with
  | [area, number] =>
    if number.all Char.isDigit
        && (number.length == 3 || (number.length > 3 && !number.startsWith "0"))
        && number != "000" then
      (AreaPrefix.read? area).map (·, number)
    else
      none
  | _ => none

-- kukw: implements REQ_007.accepts_name, REQ_007.rejects_other_name, TRACE_004.references, TRACE_004.spec_declarations; follows TraceCommentText.isIdent
/-- Whether `s` is one identifier without dots and without `«»`, such as `shows_next`. -/
def isPlainIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => isIdFirst c && cs.all isIdRest
  | [] => false

-- kukw: end

/-- Whether every component of `name` is one identifier without `«»`, so that a `kukw:` comment can name it. -/
def isPlainName (name : Name) : Bool :=
  name.components.all fun
    | .str .anonymous s => isPlainIdent s
    | _ => false

-- kukw: implements REQ_007.accepts_name, REQ_007.rejects_other_name, TRACE_004.references; follows Glossary.isTermName, TraceCommentText.isTerm
/-- Whether `s` is accepted as the reference name of a term: one identifier that does not have the form of the ID of a requirement. -/
def isValidTermName (s : String) : Bool :=
  isPlainIdent s && (splitRequirementId? s).isNone

/-- The declared requirement areas, with their descriptions. -/
initialize requirementAreaExt : SimplePersistentEnvExtension RequirementArea NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.requirementAreaExt
    addEntryFn := fun set area => set.insert area.name
    addImportedFn := fun modules =>
      modules.foldl (fun set entries => entries.foldl (fun set area => set.insert area.name) set) {}
  }

-- kukw: implements VIEW_001.summary
/--
The declared requirements, with their statements and titles, and without their
acceptance criteria, which `criterionExt` records.
-/
initialize requirementExt : SimplePersistentEnvExtension Requirement NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.requirementExt
    addEntryFn := fun set r => set.insert r.id
    addImportedFn := fun modules =>
      modules.foldl (fun set entries => entries.foldl (fun set r => set.insert r.id) set) {}
  }

-- kukw: implements REQ_003.readable, REQ_005.readable, REQ_006.readable
/-- The acceptance criteria of the declared requirements, with their verification levels. -/
initialize criterionExt : SimplePersistentEnvExtension Criterion (Array Criterion) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.criterionExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

-- kukw: implements VIEW_001.withdrawn
/-- The withdrawn requirements, with the reasons of their withdrawals. -/
initialize withdrawnRequirementExt : SimplePersistentEnvExtension WithdrawnRequirement NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.withdrawnRequirementExt
    addEntryFn := fun set w => set.insert w.id
    addImportedFn := fun modules => modules.foldl (fun set entries => entries.foldl (fun set w => set.insert w.id) set) {}
  }

-- kukw: implements REQ_007.readable
/-- The terms of the glossary, with their display names and definitions. -/
initialize glossaryExt : SimplePersistentEnvExtension GlossaryTerm NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.glossaryExt
    addEntryFn := fun set t => set.insert t.name
    addImportedFn := fun modules => modules.foldl (fun set entries => entries.foldl (fun set t => set.insert t.name) set) {}
  }

/-- The entries of `ext` in all modules of `env`: the imported ones, then the current one. -/
def allEntries [Inhabited α] [Inhabited σ] (ext : SimplePersistentEnvExtension α σ) (env : Environment) : Array α :=
  let imported := (List.range env.header.moduleNames.size).foldl
    (fun entries i => entries ++ ext.getModuleEntries env i) #[]
  imported ++ (ext.getEntries env).reverse.toArray

-- kukw: implements REQ_004.readable
/-- The requirement areas declared in `env`, with their descriptions, in the order they are declared. -/
def declaredRequirementAreas (env : Environment) : Array RequirementArea :=
  allEntries requirementAreaExt env

/-- The prefixes of the requirement areas declared in `env`, as names. -/
def requirementAreas (env : Environment) : NameSet :=
  (declaredRequirementAreas env).foldl (fun set area => set.insert area.name) {}

-- kukw: implements VIEW_001.summary
/--
The requirements declared in `env`, in the order they are declared, with their
statements and titles, and without their acceptance criteria, which `criteria`
gives.
-/
def declaredRequirements (env : Environment) : Array Requirement :=
  allEntries requirementExt env

/-- The IDs of the requirements declared in `env`. -/
def requirementIds (env : Environment) : NameSet :=
  (declaredRequirements env).foldl (fun set r => set.insert r.id) {}

-- kukw: implements REQ_003.readable, REQ_005.readable, REQ_006.readable
/-- The acceptance criteria of the requirements declared in `env`, with their verification levels, in the order they are declared. -/
def criteria (env : Environment) : Array Criterion :=
  allEntries criterionExt env

-- kukw: implements VIEW_001.withdrawn
/-- The requirements withdrawn in `env`, in the order they are withdrawn, with the reasons of their withdrawals. -/
def withdrawnRequirements (env : Environment) : Array WithdrawnRequirement :=
  allEntries withdrawnRequirementExt env

/-- The IDs of the requirements withdrawn in `env`. -/
def withdrawnRequirementIds (env : Environment) : NameSet :=
  (withdrawnRequirements env).foldl (fun set w => set.insert w.id) {}

-- kukw: implements used_id; follows RequirementIds.UsedId
/-- The IDs that are in use in `env`: those of the requirements that are declared or withdrawn. -/
def usedIds (env : Environment) : NameSet :=
  (withdrawnRequirementIds env).foldl NameSet.insert (requirementIds env)

-- kukw: implements REQ_007.readable
/-- The terms of the glossary declared in `env`, in the order they are declared, so that each comes after the terms that its definition refers to. -/
def glossaryTerms (env : Environment) : Array GlossaryTerm :=
  allEntries glossaryExt env

end Kukw

end
