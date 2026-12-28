module

public import Kukw.TraceLink
public import Requirements.Check
public import Specs.FormalBases

/-!
# Spec: the axioms of the declarations of the formal base

Which declarations `kukw check-axioms` checks, which axioms they may depend on,
and which declarations it reports with which axioms, as Lean functions on the
declarations that it reads, as `FormalBases` gives them. It
formalizes `CHECK_001`. The tests of the implementation check the claim of each
theorem with representative values.

Which modules it reads (`CHECK_001.run_at_root`), which axioms Lean records for a
declaration, and which declarations a declaration uses are at the boundary of the
spec. Lean gives the last two, and no criterion states them. The report
(`CHECK_001.report`) and the exit status (`CHECK_001.exit_status`) are at the
boundary too. A declaration
uses only declarations added before it, which the theorems that need it state
with a rank of the names of the declarations.
-/

public section

namespace DeclarationAxioms

open FormalBases

/-- The declarations among `decls` that are checked. -/
@[expose] def checked (decls : List Declaration) : List Declaration :=
  decls.filter (isOwnModule ·.moduleName)

/-- Lean's standard axioms. -/
@[expose] def standardAxioms : List LeanName :=
  [["propext"], ["Classical", "choice"], ["Quot", "sound"]]

/-- Whether a checked declaration may depend on the axiom `ax`. -/
@[expose] def allowed (ax : LeanName) : Bool :=
  standardAxioms.contains ax || ax == ["sorryAx"]

/--
The axioms that are not allowed and that the declaration `d` brings in itself:
those that no checked declaration among `decls` that `d` uses directly depends
on.
-/
@[expose] def ownAxioms (decls : List Declaration) (d : Declaration) : List LeanName :=
  d.axioms.filter fun ax =>
    !allowed ax && !(checked decls).any fun u => d.uses.contains u.name && u.axioms.contains ax

/-- The declarations among `decls` that the check reports, each with the axioms that it brings in itself. -/
@[expose] def reported (decls : List Declaration) : List (LeanName × List LeanName) :=
  ((checked decls).filter (ownAxioms decls · != [])).map fun d => (d.name, ownAxioms decls d)

/-! ## The checked declarations -/

/-- The checked declarations are exactly those of the formal base itself, among all that are read. -/
theorem mem_checked {fb : FormalBase} {d : Declaration} : d ∈ checked fb.read ↔ d ∈ fb.declarations := by
  simp [checked, FormalBase.declarations]

/-- The declarations of the formal base itself are those that are read of the module `Requirements` or `Specs`, or of a module whose name starts with one of them. -/
theorem mem_declarations {fb : FormalBase} {d : Declaration} :
    d ∈ fb.declarations ↔ d ∈ fb.read ∧ ∃ rest, d.moduleName = "Requirements" :: rest ∨ d.moduleName = "Specs" :: rest := by
  simp [FormalBase.declarations, isOwnModule_iff]

/-! ## The axioms that are reported -/

/-- A checked declaration may depend on Lean's standard axioms and on `sorryAx`, and on no other axiom. -/
theorem allowed_iff {ax : LeanName} : allowed ax = true ↔ ax ∈ standardAxioms ∨ ax = ["sorryAx"] := by
  simp [allowed]

/--
An axiom is reported for a declaration exactly when the declaration depends on
it, it is not allowed, and no checked declaration that the declaration uses
directly depends on it.
-/
theorem mem_ownAxioms {decls : List Declaration} {d : Declaration} {ax : LeanName} :
    ax ∈ ownAxioms decls d ↔ ax ∈ d.axioms ∧ allowed ax = false ∧
      ∀ u ∈ checked decls, u.name ∈ d.uses → ax ∉ u.axioms := by
  simp [ownAxioms]

/-- The check reports exactly the checked declarations that bring in an axiom that is not allowed, each with these axioms. -/
theorem mem_reported {decls : List Declaration} {r : LeanName × List LeanName} :
    r ∈ reported decls ↔ ∃ d ∈ checked decls, ownAxioms decls d ≠ [] ∧ r = (d.name, ownAxioms decls d) := by
  simp only [reported, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨d, ⟨hd, hne⟩, rfl⟩
    exact ⟨d, hd, hne, rfl⟩
  · rintro ⟨d, hd, hne, rfl⟩
    exact ⟨d, ⟨hd, hne⟩, rfl⟩

/--
When a checked declaration depends on an axiom that is not allowed, a checked
declaration that brings it in itself is reported with it: the declaration
itself, or one that it depends on.
-/
theorem exists_ownAxioms_of_not_allowed {decls : List Declaration} (rank : LeanName → Nat)
    (hrank : ∀ d ∈ decls, ∀ u ∈ decls, u.name ∈ d.uses → rank u.name < rank d.name)
    {d : Declaration} (hd : d ∈ checked decls) {ax : LeanName} (hax : ax ∈ d.axioms) (hna : allowed ax = false) :
    ∃ e ∈ checked decls, ax ∈ ownAxioms decls e := by
  induction h : rank d.name using Nat.strongRecOn generalizing d with
  | _ n ih =>
    by_cases hown : ax ∈ ownAxioms decls d
    · exact ⟨d, hd, hown⟩
    · have hnall : ¬∀ u ∈ checked decls, u.name ∈ d.uses → ax ∉ u.axioms :=
        fun hall => hown (mem_ownAxioms.mpr ⟨hax, hna, hall⟩)
      obtain ⟨u, hu, huses, hux⟩ : ∃ u ∈ checked decls, u.name ∈ d.uses ∧ ax ∈ u.axioms :=
        Classical.byContradiction fun hne => hnall fun u hu huses hux => hne ⟨u, hu, huses, hux⟩
      have hlt : rank u.name < n := h ▸ hrank d (List.mem_filter.mp hd).1 u (List.mem_filter.mp hu).1 huses
      exact ih _ hlt hu hux rfl

/--
The check reports nothing exactly when no checked declaration depends on an
axiom that is not allowed.
-/
theorem reported_eq_nil_iff {decls : List Declaration} (rank : LeanName → Nat)
    (hrank : ∀ d ∈ decls, ∀ u ∈ decls, u.name ∈ d.uses → rank u.name < rank d.name) :
    reported decls = [] ↔ ∀ d ∈ checked decls, ∀ ax ∈ d.axioms, allowed ax = true := by
  constructor
  · intro hnil d hd ax hax
    cases hna : allowed ax
    · obtain ⟨e, he, hown⟩ := exists_ownAxioms_of_not_allowed rank hrank hd hax hna
      have : (e.name, ownAxioms decls e) ∈ reported decls :=
        mem_reported.mpr ⟨e, he, List.ne_nil_of_mem hown, rfl⟩
      simp [hnil] at this
    · rfl
  · intro hall
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨d, hd, hne, -⟩ := mem_reported.mp hr
    obtain ⟨ax, hax⟩ := List.exists_mem_of_ne_nil _ hne
    have := (mem_ownAxioms.mp hax)
    simp [hall d hd ax this.1] at this

end DeclarationAxioms

end

section
open FormalBases DeclarationAxioms

formalizes CHECK_001.checked_declarations
  as ∀ (fb : FormalBase) (d : Declaration), d ∈ checked fb.read ↔ d ∈ fb.declarations
  with mem_checked
formalizes CHECK_001.checked_declarations
  as ∀ (fb : FormalBase) (d : Declaration), d ∈ fb.declarations ↔
    d ∈ fb.read ∧ ∃ rest, d.moduleName = "Requirements" :: rest ∨ d.moduleName = "Specs" :: rest
  with mem_declarations

formalizes CHECK_001.allowed_axioms
  as ∀ ax : LeanName, allowed ax = true ↔ ax ∈ standardAxioms ∨ ax = ["sorryAx"]
  with allowed_iff
formalizes CHECK_001.allowed_axioms
  as ∀ (decls : List Declaration) (r : LeanName × List LeanName),
    r ∈ reported decls ↔ ∃ d ∈ checked decls, ownAxioms decls d ≠ [] ∧ r = (d.name, ownAxioms decls d)
  with mem_reported
formalizes CHECK_001.allowed_axioms
  as ∀ (decls : List Declaration) (rank : LeanName → Nat),
    (∀ d ∈ decls, ∀ u ∈ decls, u.name ∈ d.uses → rank u.name < rank d.name) →
    ∀ d ∈ checked decls, ∀ ax ∈ d.axioms, allowed ax = false → ∃ e ∈ checked decls, ax ∈ ownAxioms decls e
  with exists_ownAxioms_of_not_allowed
formalizes CHECK_001.allowed_axioms
  as ∀ (decls : List Declaration) (rank : LeanName → Nat),
    (∀ d ∈ decls, ∀ u ∈ decls, u.name ∈ d.uses → rank u.name < rank d.name) →
    (reported decls = [] ↔ ∀ d ∈ checked decls, ∀ ax ∈ d.axioms, allowed ax = true)
  with reported_eq_nil_iff

formalizes CHECK_001.own_axioms
  as ∀ (decls : List Declaration) (d : Declaration) (ax : LeanName),
    ax ∈ ownAxioms decls d ↔ ax ∈ d.axioms ∧ allowed ax = false ∧
      ∀ u ∈ checked decls, u.name ∈ d.uses → ax ∉ u.axioms
  with mem_ownAxioms

end
