module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.DeclarationKinds

/-!
# Spec: the links of the specs

What is written with `formalizes` in a spec, as the checks of Kukw see it: a
link to an acceptance criterion, with what it links, or a link to a term of the
glossary. `SpecLink`, `LinkedProperty` and `LinkedTemporalProperty` represent
terms. The specs of the checks share these types: `CriterionLinks` for the links
that the level of a criterion allows, `RequirementProofs` for the proofs of a
criterion, and `RequirementView` for the links that are shown.

That `formalizes` gives a link (`TRACE_001.links`, `TRACE_006.links`), what a
declaration is (`TRACE_001.rejects_definition`, `TRACE_001.proposition_needed`,
`TRACE_001.formula_checked`, `TRACE_006.rejects_other_declaration`), whether a theorem
is about a Veil model (`TRACE_003.about_model`), which theorems prove it
(`TRACE_002.veil_proof`), and whether these exist (`TRACE_001.formula_proved`,
`TRACE_001.progress_needed`) and depend on `sorryAx`, are at the boundary of the specs.
Lean gives what a theorem depends on, and no criterion states it.
-/

public section

namespace SpecLinks

open DeclarationKinds

/-- A verification condition that Veil generates for a model. -/
structure Condition where
  /-- Whether it is an alternative that Veil does not prove. -/
  alternative : Bool
  /-- Whether its theorem depends on `sorryAx`, or `none` when the theorem does not exist. -/
  usesSorry : Option Bool
  deriving DecidableEq

/-- What proves a temporal property of a Veil model that is linked inside its model with its formula. -/
structure TemporalProof where
  /-- The theorem that proves the property: whether it depends on `sorryAx`, or `none` when it does not exist. -/
  stated : Option Bool
  /-- The theorem that every state of the model has a next one, likewise. -/
  progress : Option Bool
  /-- The verification conditions of the model. -/
  conditions : List Condition
  deriving DecidableEq

/-- What a link of a spec links to a criterion. -/
inductive Linked where
  /-- A theorem, and whether it depends on `sorryAx`. -/
  | theorem (usesSorry : Bool)
  /-- A theorem about a Veil model, likewise. -/
  | modelTheorem (usesSorry : Bool)
  /-- An `invariant` or a `safety` property of a Veil model, linked inside its model. -/
  | property
  /-- A temporal property of a Veil model, linked inside its model with its formula, and what proves it. -/
  | temporal (p : TemporalProof)
  /-- Another declaration of a Veil model, linked inside that model. -/
  | modelDeclaration
  deriving DecidableEq

/-- What the linked declaration is, or `none` for another declaration of a Veil model, which the link does not tell apart further. -/
@[expose] def Linked.kind? : Linked → Option Kind
  | .theorem _ | .modelTheorem _ => some .theorem
  | .property => some .property
  | .temporal _ => some .temporal
  | .modelDeclaration => none

/-- A link to a criterion: the ID of its requirement and its name, the declaration, and what it is. -/
structure CriterionLink where
  criterion : String × String
  declaration : String
  linked : Linked
  deriving DecidableEq

/-- A link to a term: its reference name, and the declaration. -/
structure TermLink where
  term : String
  declaration : String
  deriving DecidableEq

/-- What is written with `formalizes` in a spec. -/
inductive SpecLink where
  | criterion (l : CriterionLink)
  | term (l : TermLink)
  deriving DecidableEq

/-- The links to criteria among `links`. -/
@[expose] def linksToCriteria (links : List SpecLink) : List CriterionLink :=
  links.filterMap fun
    | .criterion l => some l
    | .term _ => none

/-- The links to terms among `links`. -/
@[expose] def linksToTerms (links : List SpecLink) : List TermLink :=
  links.filterMap fun
    | .term l => some l
    | .criterion _ => none

/-- A link to a criterion is among the links to criteria exactly when it is a link. -/
theorem mem_linksToCriteria {links : List SpecLink} {l : CriterionLink} :
    l ∈ linksToCriteria links ↔ .criterion l ∈ links := by
  simp only [linksToCriteria, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

/-- A link to a term is among the links to terms exactly when it is a link. -/
theorem mem_linksToTerms {links : List SpecLink} {l : TermLink} :
    l ∈ linksToTerms links ↔ .term l ∈ links := by
  simp only [linksToTerms, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> simp_all
  · exact fun h => ⟨_, h, rfl⟩

/-- A link of a property of a Veil model. -/
abbrev LinkedProperty := { l : CriterionLink // l.linked = .property }

/-- A link of a temporal property of a Veil model with its formula. -/
abbrev LinkedTemporalProperty := { l : CriterionLink // ∃ p, l.linked = .temporal p }

end SpecLinks

end

section
open SpecLinks

formalizes spec_link with SpecLink
formalizes linked_property with LinkedProperty
formalizes linked_temporal_property with LinkedTemporalProperty

end
