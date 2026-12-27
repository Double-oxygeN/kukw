module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.VerificationLevels

/-!
# Spec: the proofs of a criterion to be proved

How `kukw check-axioms` decides whether an acceptance criterion has complete
proofs, as Lean functions on the verification level of the criterion and on
what the check sees of each declaration linked to it: a theorem and whether it
depends on `sorryAx`, a temporal property of a Veil model linked inside the
model with its formula, the theorems that prove it and the verification
conditions of the model, or another declaration of a Veil model, which is not
part of the proof. It formalizes `TRACE_002`. The tests of the implementation check the claim of
each theorem with representative values.

What the check sees is at the boundary of the spec: which declaration is a
theorem, which axioms Lean records for it, and which verification conditions
Veil generates for a model and records when a property is linked.
-/

public section

namespace RequirementProofs

/-- A verification condition that Veil generates for a model. -/
structure Condition where
  /-- Whether it is an alternative that Veil does not prove, such as one in the style of transitions. -/
  alternative : Bool
  /-- Whether its theorem depends on `sorryAx`, or `none` when the theorem does not exist. -/
  usesSorry : Option Bool
  deriving DecidableEq

/-- A declaration linked to an acceptance criterion. -/
inductive Linked where
  /-- A theorem, and whether it depends on `sorryAx`. -/
  | theorem (usesSorry : Bool)
  /--
  A temporal property of a Veil model, linked inside the model with its formula.
  `stated` is the theorem that proves the property, and `progress` the theorem
  that every state of the model has a next one: whether each depends on
  `sorryAx`, or `none` when it does not exist. `conditions` are the verification
  conditions of the model.
  -/
  | temporal (stated progress : Option Bool) (conditions : List Condition)
  /-- Another declaration of a Veil model, such as an action. -/
  | other

/-- The verification conditions among `conditions` that Veil proves: those that are not alternatives. -/
@[expose] def proved (conditions : List Condition) : List Condition :=
  conditions.filter (!·.alternative)

/-- The proof of a temporal property: the theorem that proves it, the theorem that every state has a next one, and the verification conditions of its model that Veil proves. -/
@[expose] def proof (stated progress : Option Bool) (conditions : List Condition) : List (Option Bool) :=
  stated :: progress :: (proved conditions).map (·.usesSorry)

/-- Whether a linked declaration is a complete proof. -/
@[expose] def complete : Linked → Bool
  | .theorem usesSorry => !usesSorry
  | .temporal stated progress conditions =>
    !(proved conditions).isEmpty && (proof stated progress conditions).all (· == some false)
  | .other => false

/-- Whether a linked declaration is part of the proof of its criterion: a theorem or a temporal property. -/
@[expose] def isProof : Linked → Bool
  | .other => false
  | _ => true

/--
Whether a criterion with the decided verification level `level`, linked to the
declarations `links`, passes the check: below `proved`, always, and at
`proved`, when every linked declaration that is part of its proof is complete.
-/
@[expose] def passes (level : VerificationLevels.Level) (links : List Linked) : Bool :=
  level != .proved || links.all fun d => !isProof d || complete d

/-! ## The proof of a temporal property -/

/-- The proof of a temporal property has the theorem that proves it, the theorem that every state has a next one, and every verification condition of its model that is not an alternative, and nothing else. -/
theorem mem_proof {stated progress : Option Bool} {conditions : List Condition} {t : Option Bool} :
    t ∈ proof stated progress conditions ↔
      t = stated ∨ t = progress ∨ ∃ c ∈ conditions, c.alternative = false ∧ c.usesSorry = t := by
  simp [proof, proved, and_assoc]

/-- A temporal property is proved completely exactly when its model has a verification condition that Veil proves, and every theorem of its proof exists and none depends on `sorryAx`. -/
theorem complete_temporal {stated progress : Option Bool} {conditions : List Condition} :
    complete (.temporal stated progress conditions) = true ↔
      proved conditions ≠ [] ∧ ∀ t ∈ proof stated progress conditions, t = some false := by
  simp [complete]

/-! ## What fails the check -/

/-- A criterion to be proved fails the check exactly when a linked theorem or temporal property is not a complete proof. -/
theorem passes_proved {links : List Linked} :
    passes .proved links = true ↔ ∀ d ∈ links, isProof d = true → complete d = true := by
  simp only [passes, bne_self_eq_false, Bool.false_or, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine forall_congr' fun d => forall_congr' fun _ => ?_
  cases isProof d <;> simp

/-- A temporal property whose proof lacks a theorem is not a complete proof. -/
theorem not_complete_of_missing {stated progress : Option Bool} {conditions : List Condition}
    (h : none ∈ proof stated progress conditions) : complete (.temporal stated progress conditions) = false := by
  cases hp : complete (.temporal stated progress conditions)
  · rfl
  · cases complete_temporal.mp hp |>.2 none h

/-- A temporal property of a model without verification conditions is not a complete proof. -/
theorem not_complete_of_proved_nil {stated progress : Option Bool} {conditions : List Condition}
    (h : proved conditions = []) : complete (.temporal stated progress conditions) = false := by
  simp [complete, h]

/-- A linked theorem that depends on `sorryAx` is not a complete proof. -/
theorem not_complete_theorem_sorry : complete (.theorem true) = false := rfl

/-- A temporal property whose proof has a theorem that depends on `sorryAx` is not a complete proof. -/
theorem not_complete_of_sorry {stated progress : Option Bool} {conditions : List Condition}
    (h : some true ∈ proof stated progress conditions) :
    complete (.temporal stated progress conditions) = false := by
  cases hp : complete (.temporal stated progress conditions)
  · rfl
  · cases complete_temporal.mp hp |>.2 (some true) h

/-- Below the level `proved`, every criterion passes the check, whatever its proofs depend on. -/
theorem passes_of_ne_proved {level : VerificationLevels.Level} (h : level ≠ .proved) (links : List Linked) :
    passes level links = true := by
  simp [passes, h]

end RequirementProofs

end

section
open RequirementProofs

formalizes linked_temporal_property with Linked.temporal

formalizes TRACE_002.veil_proof
  as ∀ (stated progress : Option Bool) (conditions : List Condition) (t : Option Bool),
    t ∈ proof stated progress conditions ↔
      t = stated ∨ t = progress ∨ ∃ c ∈ conditions, c.alternative = false ∧ c.usesSorry = t
  with mem_proof
formalizes TRACE_002.veil_proof
  as ∀ (stated progress : Option Bool) (conditions : List Condition),
    complete (.temporal stated progress conditions) = true ↔
      proved conditions ≠ [] ∧ ∀ t ∈ proof stated progress conditions, t = some false
  with complete_temporal

formalizes TRACE_002.missing_proof
  as ∀ (stated progress : Option Bool) (conditions : List Condition),
    none ∈ proof stated progress conditions → complete (.temporal stated progress conditions) = false
  with not_complete_of_missing
formalizes TRACE_002.missing_proof
  as ∀ (stated progress : Option Bool) (conditions : List Condition),
    proved conditions = [] → complete (.temporal stated progress conditions) = false
  with not_complete_of_proved_nil
formalizes TRACE_002.missing_proof
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, isProof d = true → complete d = true
  with passes_proved

formalizes TRACE_002.sorry_found as complete (.theorem true) = false with not_complete_theorem_sorry
formalizes TRACE_002.sorry_found
  as ∀ (stated progress : Option Bool) (conditions : List Condition),
    some true ∈ proof stated progress conditions → complete (.temporal stated progress conditions) = false
  with not_complete_of_sorry
formalizes TRACE_002.sorry_found
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, isProof d = true → complete d = true
  with passes_proved

formalizes TRACE_002.below_proved
  as ∀ level : VerificationLevels.Level, level ≠ .proved → ∀ links, passes level links = true
  with passes_of_ne_proved

end
