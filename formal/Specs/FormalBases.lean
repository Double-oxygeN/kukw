module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.DeclarationKinds
public import Specs.SpecLinks
public import Specs.VerificationLevels

/-!
# Spec: the formal base of a project

What the commands of Kukw see of the formal base of a project. `FormalBase` and
`Criterion` represent terms, and the specs of the commands share them: `FormalBaseDir` for
the directory from which it is read, `DeclarationAxioms` for the axioms of its
declarations, and `TraceComments` for the comments that name them.

Lean reads the modules of the formal base together with everything that they import,
such as Kukw, Veil and other dependencies. Only the declarations of the modules
`Requirements` and `Specs`, and of the modules below them, belong to the formal base.
Which modules are read (`CHECK_001.run_at_root`, `TRACE_003.run_at_root`,
`VIEW_001.run_at_root`), which criteria the requirements have, with their
levels (`REQ_003.readable`, `REQ_006.readable`), what Lean records for a declaration
(`TRACE_005.reads_formal_base`), and which declarations a link lets code follow
(`TRACE_005.followed_declarations`, `TRACE_005.followed_model`,
`TRACE_005.not_followed`), are at the boundary of the specs.
-/

public section

namespace FormalBases

open DeclarationKinds SpecLinks

/-- A name of Lean, of a declaration, an axiom or a module, as its components, such as `["Specs", "Foo"]` for `Specs.Foo`. -/
abbrev LeanName := List String

/-- An acceptance criterion: the ID of its requirement, such as `CORE_001`, its name, such as `prints_version`, and its verification level. -/
structure Criterion where
  requirementId : String
  name : String
  level : VerificationLevels.Level
  deriving DecidableEq

/-- A declaration that is read, of the formal base or of a dependency. -/
structure Declaration where
  /-- Its name. -/
  name : LeanName
  /-- The name of its module. -/
  moduleName : LeanName
  /-- What it is. -/
  kind : Kind
  /-- The axioms that it depends on, directly or through the declarations that it uses. -/
  axioms : List LeanName
  /-- The names of the declarations that it uses directly. -/
  uses : List LeanName

/-- What the commands see of the formal base of a project. -/
structure FormalBase where
  /-- The declarations that are read, also those of the dependencies of the formal base. -/
  read : List Declaration
  /-- The IDs of the requirements. -/
  requirements : List String
  /-- The withdrawn IDs. -/
  withdrawn : List String
  /-- The criteria of the requirements. -/
  criteria : List Criterion
  /-- The links of the specs. -/
  links : List SpecLink
  /-- The names of the declarations that a link to a criterion lets code follow: the definitions and the types that its claim uses, or an action or a component of its Veil model. -/
  followable : CriterionLink → List String

/-- Whether a module belongs to the formal base: it is `Requirements` or `Specs`, or its name starts with one of them. -/
@[expose] def isOwnModule : LeanName → Bool
  | root :: _ => root == "Requirements" || root == "Specs"
  | [] => false

/-- The declarations of the formal base itself: those of its modules. -/
@[expose] def FormalBase.declarations (fb : FormalBase) : List Declaration :=
  fb.read.filter (isOwnModule ·.moduleName)

/-- What the declaration with the full name `name`, such as `Foo.bar`, of the formal base is, or `none` when the formal base has none of this name, also when a dependency has one. -/
@[expose] def FormalBase.declaration (fb : FormalBase) (name : String) : Option Kind :=
  (fb.declarations.find? fun d => ".".intercalate d.name == name).map (·.kind)

/-- Whether `id.name` is the name of an acceptance criterion. -/
@[expose] def FormalBase.declares (fb : FormalBase) (id name : String) : Prop :=
  id ∈ fb.requirements ∧ ∃ c ∈ fb.criteria, c.requirementId = id ∧ c.name = name

instance (fb : FormalBase) (id name : String) : Decidable (fb.declares id name) := by
  unfold FormalBase.declares
  infer_instance

/-- A module belongs to the formal base exactly when its name starts with `Requirements` or `Specs`. -/
theorem isOwnModule_iff {m : LeanName} :
    isOwnModule m = true ↔ ∃ rest, m = "Requirements" :: rest ∨ m = "Specs" :: rest := by
  cases m with
  | nil => simp [isOwnModule]
  | cons root rest =>
    simp only [isOwnModule, Bool.or_eq_true, beq_iff_eq, List.cons.injEq]
    constructor
    · rintro (h | h) <;> exact ⟨rest, by simp [h]⟩
    · rintro ⟨r, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> simp [h]

end FormalBases

end

section
open FormalBases

formalizes formal_base with FormalBase
formalizes acceptance_criterion with Criterion

end
