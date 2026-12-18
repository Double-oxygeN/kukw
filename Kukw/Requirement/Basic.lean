module

public import Lean

/-!
# Requirements: data

The structures of requirements, their acceptance criteria, requirement areas
and withdrawals, the form of requirement IDs, and the environment extensions
that record which of them are declared. The commands that declare them are in
`Kukw.Requirement`.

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

-- kukw: implements REQ_004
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

-- kukw: implements REQ_003
/--
How an acceptance criterion is verified. It is decided during clarification for
each criterion of a requirement whose decided formal level is "specified" or
higher.
-/
inductive CriterionMark where
  /-- A spec formalizes the criterion: a property or a theorem links to it with `formalizes`. -/
  | formalized
  /-- Tests check the criterion, for the reason given, such as the boundary of the model. -/
  | tested (reason : String)
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements REQ_005
/--
The condition of a pattern of EARS that comes right before its response: an
event, written after `when`, or an unwanted behavior, written after `if`. A
pattern has at most one of them.
-/
inductive CriterionTrigger where
  /-- An event, written after `when`: the pattern is event-driven. -/
  | event (text : String)
  /-- An unwanted behavior, written after `if`: the pattern is about unwanted behavior. -/
  | unwanted (text : String)
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements REQ_005
/--
The pattern of EARS of an acceptance criterion: the text of each of its slots,
in any language, as written after its keyword. A pattern with a response alone
is ubiquitous. There is no slot for the system: the response is what the system
whose requirement it is does.
-/
structure CriterionPattern where
  /-- The feature, written after `where`, if the pattern has one. -/
  feature : Option String := none
  /-- The state, written after `while`, if the pattern has one. -/
  state : Option String := none
  /-- The event or the unwanted behavior, written after `when` or `if`, if the pattern has one. -/
  trigger : Option CriterionTrigger := none
  /-- What the system does, written after `shall`. -/
  response : String
  deriving Repr, DecidableEq, Inhabited

-- kukw: implements REQ_003, REQ_005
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
  /-- How the criterion is verified, or `none` when the decided formal level of the requirement is "none". -/
  mark : Option CriterionMark := none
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
  /-- The formal level decided during clarification. -/
  formalLevel : FormalLevel
  /-- The acceptance criteria: how to tell that the requirement is met. -/
  acceptance : List Criterion := []
  deriving Repr, Inhabited

-- kukw: implements REQ_002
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

-- kukw: implements REQ_004; follows RequirementIdText.isAreaPrefix
/-- Whether `s` is a valid area prefix: an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`. -/
def isValidAreaPrefix (s : String) : Bool :=
  match s.toList with
  | c :: cs => c.isUpper && cs.all fun c => c.isUpper || c.isDigit
  | [] => false

-- kukw: implements REQ_004; follows RequirementIdText.readId
/--
Splits a requirement ID such as `CORE_001` into its area prefix `CORE` and its number `001`.
Returns `none` if the ID does not have this form: the number must be padded with
leading zeros to exactly three digits, or have more digits and no leading zero.
Numbers start at `001`, so `000` is rejected.
-/
def splitRequirementId? (s : String) : Option (String × String) :=
  match s.splitOn "_" with
  | [area, number] =>
    if isValidAreaPrefix area && number.all Char.isDigit
        && (number.length == 3 || (number.length > 3 && !number.startsWith "0"))
        && number != "000" then
      some (area, number)
    else
      none
  | _ => none

-- kukw: implements REQ_004
/-- The declared requirement areas, with their descriptions. -/
initialize requirementAreaExt : SimplePersistentEnvExtension RequirementArea NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.requirementAreaExt
    addEntryFn := fun set area => set.insert area.name
    addImportedFn := fun modules =>
      modules.foldl (fun set entries => entries.foldl (fun set area => set.insert area.name) set) {}
  }

-- kukw: implements VIEW_001
/--
The declared requirements, with their statements, titles and the formal levels
decided for them, and without their acceptance criteria, which `criterionExt`
records.
-/
initialize requirementExt : SimplePersistentEnvExtension Requirement (NameMap FormalLevel) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.requirementExt
    addEntryFn := fun map r => map.insert r.id r.formalLevel
    addImportedFn := fun modules =>
      modules.foldl (fun map entries => entries.foldl (fun map r => map.insert r.id r.formalLevel) map) {}
  }

-- kukw: implements REQ_003
/-- The acceptance criteria of the declared requirements. -/
initialize criterionExt : SimplePersistentEnvExtension Criterion (Array Criterion) ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.criterionExt
    addEntryFn := Array.push
    addImportedFn := fun modules => modules.foldl (· ++ ·) #[]
  }

-- kukw: implements REQ_002, VIEW_001
/-- The withdrawn requirements, with the reasons of their withdrawals. -/
initialize withdrawnRequirementExt : SimplePersistentEnvExtension WithdrawnRequirement NameSet ←
  registerSimplePersistentEnvExtension {
    name := `Kukw.withdrawnRequirementExt
    addEntryFn := fun set w => set.insert w.id
    addImportedFn := fun modules => modules.foldl (fun set entries => entries.foldl (fun set w => set.insert w.id) set) {}
  }

/-- The entries of `ext` in all modules of `env`: the imported ones, then the current one. -/
def allEntries [Inhabited α] [Inhabited σ] (ext : SimplePersistentEnvExtension α σ) (env : Environment) : Array α :=
  let imported := (List.range env.header.moduleNames.size).foldl
    (fun entries i => entries ++ ext.getModuleEntries env i) #[]
  imported ++ (ext.getEntries env).reverse.toArray

-- kukw: implements REQ_004
/-- The requirement areas declared in `env`, with their descriptions, in the order they are declared. -/
def declaredRequirementAreas (env : Environment) : Array RequirementArea :=
  allEntries requirementAreaExt env

-- kukw: implements REQ_004
/-- The prefixes of the requirement areas declared in `env`. -/
def requirementAreas (env : Environment) : NameSet :=
  (declaredRequirementAreas env).foldl (fun set area => set.insert area.name) {}

-- kukw: implements VIEW_001
/--
The requirements declared in `env`, in the order they are declared, with their
statements, titles and decided formal levels, and without their acceptance
criteria, which `criteria` gives.
-/
def declaredRequirements (env : Environment) : Array Requirement :=
  allEntries requirementExt env

/-- The requirements declared in `env`, with the formal level decided for each. -/
def requirementFormalLevels (env : Environment) : NameMap FormalLevel :=
  (declaredRequirements env).foldl (fun map r => map.insert r.id r.formalLevel) {}

/-- The IDs of the requirements declared in `env`. -/
def requirementIds (env : Environment) : NameSet :=
  (requirementFormalLevels env).foldl (fun set id _ => set.insert id) {}

-- kukw: implements REQ_003
/-- The acceptance criteria of the requirements declared in `env`, in the order they are declared. -/
def criteria (env : Environment) : Array Criterion :=
  allEntries criterionExt env

-- kukw: implements VIEW_001
/-- The requirements withdrawn in `env`, in the order they are withdrawn, with the reasons of their withdrawals. -/
def withdrawnRequirements (env : Environment) : Array WithdrawnRequirement :=
  allEntries withdrawnRequirementExt env

-- kukw: implements REQ_002
/-- The IDs of the requirements withdrawn in `env`. -/
def withdrawnRequirementIds (env : Environment) : NameSet :=
  (withdrawnRequirements env).foldl (fun set w => set.insert w.id) {}

end Kukw

end
