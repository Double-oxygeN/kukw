module

public import Kukw.TraceLink
public import Requirements.Trace

/-!
# Spec: the proofs of a requirement to be proved

How `kukw check-axioms` decides whether a requirement has complete proofs, as
Lean functions on what the check sees of each linked declaration: a theorem and
whether it depends on `sorryAx`, a property of a Veil model linked inside the
model and the verification conditions of the model, or any other declaration.
It formalizes `TRACE_002`. The tests of the implementation check the claim of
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

/-- A declaration linked to an acceptance criterion of a requirement. -/
inductive Linked where
  /-- A theorem, and whether it depends on `sorryAx`. -/
  | theorem (usesSorry : Bool)
  /-- A property of a Veil model, linked inside the model, with the verification conditions of the model. -/
  | property (conditions : List Condition)
  /-- Any other declaration, such as an action, a definition, or a property linked outside its model. -/
  | other

/-- The proof of a property: the verification conditions of its model that are not alternatives. -/
@[expose] def proof (conditions : List Condition) : List Condition :=
  conditions.filter (!·.alternative)

/-- Whether a linked declaration is a complete proof. -/
@[expose] def complete : Linked → Bool
  | .theorem usesSorry => !usesSorry
  | .property conditions => !(proof conditions).isEmpty && (proof conditions).all (·.usesSorry == some false)
  | .other => false

/-- Whether a requirement with the decided formal level `level`, linked to the declarations `links`, passes the check. -/
@[expose] def passes (level : Kukw.FormalLevel) (links : List Linked) : Bool :=
  level != .proved || links.all complete

/-! ## The proof of a property -/

/-- The proof of a property is every verification condition of its model that is not an alternative. -/
theorem mem_proof {conditions : List Condition} {c : Condition} :
    c ∈ proof conditions ↔ c ∈ conditions ∧ c.alternative = false := by
  simp [proof]

/-- A property is proved completely exactly when its proof has a theorem for every condition, and none depends on `sorryAx`. -/
theorem complete_property {conditions : List Condition} :
    complete (.property conditions) = true ↔
      proof conditions ≠ [] ∧ ∀ c ∈ proof conditions, c.usesSorry = some false := by
  simp [complete]

/-! ## What fails the check -/

/-- A requirement to be proved fails the check when one of its linked declarations is not a complete proof. -/
theorem passes_proved {links : List Linked} :
    passes .proved links = true ↔ ∀ d ∈ links, complete d = true := by
  simp [passes]

/-- A property whose proof has a condition without a theorem is not a complete proof. -/
theorem not_complete_of_missing {conditions : List Condition} {c : Condition}
    (h : c ∈ proof conditions) (hc : c.usesSorry = none) : complete (.property conditions) = false := by
  cases hp : complete (.property conditions)
  · rfl
  · rw [complete_property.mp hp |>.2 c h] at hc
    cases hc

/-- A property without verification conditions, such as one linked before `#gen_spec`, is not a complete proof. -/
theorem not_complete_of_proof_nil {conditions : List Condition} (h : proof conditions = []) :
    complete (.property conditions) = false := by
  simp [complete, h]

/-- A declaration that is neither a theorem nor a property linked inside its model is not a proof. -/
theorem not_complete_other : complete .other = false := rfl

/-- A linked theorem that depends on `sorryAx` is not a complete proof. -/
theorem not_complete_theorem_sorry : complete (.theorem true) = false := rfl

/-- A property whose proof has a theorem that depends on `sorryAx` is not a complete proof. -/
theorem not_complete_of_sorry {conditions : List Condition} {c : Condition}
    (h : c ∈ proof conditions) (hc : c.usesSorry = some true) : complete (.property conditions) = false := by
  cases hp : complete (.property conditions)
  · rfl
  · rw [complete_property.mp hp |>.2 c h] at hc
    cases hc

/-- Below the formal level "proved", every requirement passes the check, whatever its proofs depend on. -/
theorem passes_of_ne_proved {level : Kukw.FormalLevel} (h : level ≠ .proved) (links : List Linked) :
    passes level links = true := by
  simp [passes, h]

end RequirementProofs

end

section
open RequirementProofs

formalizes TRACE_002.veil_proof
  as ∀ (conditions : List Condition) (c : Condition),
    c ∈ proof conditions ↔ c ∈ conditions ∧ c.alternative = false
  with mem_proof
formalizes TRACE_002.veil_proof
  as ∀ conditions : List Condition, complete (.property conditions) = true ↔
    proof conditions ≠ [] ∧ ∀ c ∈ proof conditions, c.usesSorry = some false
  with complete_property

formalizes TRACE_002.missing_proof
  as ∀ (conditions : List Condition) (c : Condition),
    c ∈ proof conditions → c.usesSorry = none → complete (.property conditions) = false
  with not_complete_of_missing
formalizes TRACE_002.missing_proof
  as ∀ conditions : List Condition, proof conditions = [] → complete (.property conditions) = false
  with not_complete_of_proof_nil
formalizes TRACE_002.missing_proof
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, complete d = true
  with passes_proved

formalizes TRACE_002.not_proof as complete .other = false with not_complete_other
formalizes TRACE_002.not_proof
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, complete d = true
  with passes_proved

formalizes TRACE_002.sorry_found as complete (.theorem true) = false with not_complete_theorem_sorry
formalizes TRACE_002.sorry_found
  as ∀ (conditions : List Condition) (c : Condition),
    c ∈ proof conditions → c.usesSorry = some true → complete (.property conditions) = false
  with not_complete_of_sorry
formalizes TRACE_002.sorry_found
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, complete d = true
  with passes_proved

formalizes TRACE_002.below_proved
  as ∀ level : Kukw.FormalLevel, level ≠ .proved → ∀ links, passes level links = true
  with passes_of_ne_proved

end
