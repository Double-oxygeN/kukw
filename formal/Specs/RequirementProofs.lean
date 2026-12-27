module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.SpecLinks
public import Specs.VerificationLevels

/-!
# Spec: the proofs of a criterion to be proved

How `kukw check-axioms` decides whether an acceptance criterion has complete
proofs, as Lean functions on the verification level of the criterion and on
what the check sees of each declaration linked to it: a theorem and whether it
depends on `sorryAx`, a temporal property of a Veil model linked inside the
model with its formula, the theorems that prove it and the verification
conditions of the model, or another declaration of a Veil model, which is not
part of the proof. `SpecLinks` gives what is linked. It formalizes `TRACE_002`.
The tests of the implementation check the claim of each theorem with
representative values.

What the check sees is at the boundary of the spec: which declaration is a
theorem, which axioms Lean records for it, and which verification conditions
Veil generates for a model and records when a property is linked.
-/

public section

namespace RequirementProofs

open SpecLinks

/-- The verification conditions among `conditions` that Veil proves: those that are not alternatives. -/
@[expose] def proved (conditions : List Condition) : List Condition :=
  conditions.filter (!·.alternative)

/-- The proof of a temporal property: the theorem that proves it, the theorem that every state has a next one, and the verification conditions of its model that Veil proves. -/
@[expose] def proof (p : LinkedTemporalProperty) : List (Option Bool) :=
  p.stated :: p.progress :: (proved p.conditions).map (·.usesSorry)

/-- Whether a linked declaration is a complete proof. -/
@[expose] def complete : Linked → Bool
  | .theorem usesSorry | .modelTheorem usesSorry => !usesSorry
  | .temporal p => !(proved p.conditions).isEmpty && (proof p).all (· == some false)
  | .property | .modelDeclaration => false

/-- Whether a linked declaration is part of the proof of its criterion: a theorem or a temporal property. -/
@[expose] def isProof : Linked → Bool
  | .property | .modelDeclaration => false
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
theorem mem_proof {p : LinkedTemporalProperty} {t : Option Bool} :
    t ∈ proof p ↔
      t = p.stated ∨ t = p.progress ∨ ∃ c ∈ p.conditions, c.alternative = false ∧ c.usesSorry = t := by
  simp [proof, proved, and_assoc]

/-- A temporal property is proved completely exactly when its model has a verification condition that Veil proves, and every theorem of its proof exists and none depends on `sorryAx`. -/
theorem complete_temporal {p : LinkedTemporalProperty} :
    complete (.temporal p) = true ↔
      proved p.conditions ≠ [] ∧ ∀ t ∈ proof p, t = some false := by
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
theorem not_complete_of_missing {p : LinkedTemporalProperty}
    (h : none ∈ proof p) : complete (.temporal p) = false := by
  cases hp : complete (.temporal p)
  · rfl
  · cases complete_temporal.mp hp |>.2 none h

/-- A temporal property of a model without verification conditions is not a complete proof. -/
theorem not_complete_of_proved_nil {p : LinkedTemporalProperty}
    (h : proved p.conditions = []) : complete (.temporal p) = false := by
  simp [complete, h]

/-- A linked theorem that depends on `sorryAx` is not a complete proof. -/
theorem not_complete_theorem_sorry : complete (.theorem true) = false ∧ complete (.modelTheorem true) = false := ⟨rfl, rfl⟩

/-- A temporal property whose proof has a theorem that depends on `sorryAx` is not a complete proof. -/
theorem not_complete_of_sorry {p : LinkedTemporalProperty}
    (h : some true ∈ proof p) :
    complete (.temporal p) = false := by
  cases hp : complete (.temporal p)
  · rfl
  · cases complete_temporal.mp hp |>.2 (some true) h

/-- Below the level `proved`, every criterion passes the check, whatever its proofs depend on. -/
theorem passes_of_ne_proved {level : VerificationLevels.Level} (h : level ≠ .proved) (links : List Linked) :
    passes level links = true := by
  simp [passes, h]

end RequirementProofs

end

section
open SpecLinks RequirementProofs

formalizes TRACE_002.veil_proof
  as ∀ (p : LinkedTemporalProperty) (t : Option Bool),
    t ∈ proof p ↔
      t = p.stated ∨ t = p.progress ∨ ∃ c ∈ p.conditions, c.alternative = false ∧ c.usesSorry = t
  with mem_proof
formalizes TRACE_002.veil_proof
  as ∀ (p : LinkedTemporalProperty),
    complete (.temporal p) = true ↔
      proved p.conditions ≠ [] ∧ ∀ t ∈ proof p, t = some false
  with complete_temporal

formalizes TRACE_002.missing_proof
  as ∀ (p : LinkedTemporalProperty),
    none ∈ proof p → complete (.temporal p) = false
  with not_complete_of_missing
formalizes TRACE_002.missing_proof
  as ∀ (p : LinkedTemporalProperty),
    proved p.conditions = [] → complete (.temporal p) = false
  with not_complete_of_proved_nil
formalizes TRACE_002.missing_proof
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, isProof d = true → complete d = true
  with passes_proved

formalizes TRACE_002.sorry_found as complete (.theorem true) = false ∧ complete (.modelTheorem true) = false with not_complete_theorem_sorry
formalizes TRACE_002.sorry_found
  as ∀ (p : LinkedTemporalProperty),
    some true ∈ proof p → complete (.temporal p) = false
  with not_complete_of_sorry
formalizes TRACE_002.sorry_found
  as ∀ links : List Linked, passes .proved links = true ↔ ∀ d ∈ links, isProof d = true → complete d = true
  with passes_proved

formalizes TRACE_002.below_proved
  as ∀ level : VerificationLevels.Level, level ≠ .proved → ∀ links, passes level links = true
  with passes_of_ne_proved

end
