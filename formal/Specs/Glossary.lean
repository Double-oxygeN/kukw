module

public import Kukw.TraceLink
public import Requirements.Req
public import Specs.RequirementIdText
public import Specs.TraceCommentText

/-!
# Spec: the glossary

Which terms the glossary accepts, as Lean functions on the reference names of
the terms: the form of a reference name, the module in which a term is
declared, that it is declared once, and that every reference names a term that
is declared before it. It formalizes `REQ_007`. The tests of the implementation
check the claim of each theorem with representative values.

The glossary is the list of the terms that are declared where a command stands,
in its module or in a module that its module imports, the latest first. How a
string is read into text and references, the display names, the texts of the
definitions and the errors are at the boundary of the spec, and so are the
characters of an identifier of Lean, which the spec takes as
`TraceCommentText.IdentChars`. The theorems on the dot and on `«»` assume that
these are not among them.

The links at the end of the module state, for each theorem that formalizes an
acceptance criterion of `REQ_007`, the proposition that it proves.
-/

public section

namespace Glossary

open TraceCommentText (IdentChars isIdent isPlain)

variable (ic : IdentChars)

/-- Whether `cs` is accepted as the reference name of a term: one identifier that does not have the form of the ID of a requirement. -/
@[expose] def isTermName (cs : List Char) : Bool :=
  isIdent ic cs && (RequirementIdText.readId (.ofList cs)).isNone

/-- A term: its reference name, and the reference names of the terms that its definition refers to. -/
structure Term where
  name : String
  refs : List String

/-- The reference names of the terms of a glossary. -/
@[expose] def names (glossary : List Term) : List String :=
  glossary.map (·.name)

/-- Whether every reference among `refs`, of a criterion or of a definition, names a term of the glossary. -/
@[expose] def resolves (glossary : List Term) (refs : List String) : Bool :=
  refs.all fun r => decide (r ∈ names glossary)

/-- The module that declares the terms. -/
@[expose] def glossaryModule : String := "Requirements.Glossary"

/-- The glossary after the term `t` is declared in the module `mod`, or `none` when the declaration is an error. -/
@[expose] def declare (mod : String) (glossary : List Term) (t : Term) : Option (List Term) :=
  if isTermName ic t.name.toList = true ∧ mod = glossaryModule ∧ t.name ∉ names glossary ∧
      resolves glossary t.refs = true then
    some (t :: glossary)
  else none

/-- A glossary whose terms were declared one after another. -/
inductive Declared : List Term → Prop
  | empty : Declared []
  | declare {mod : String} {glossary glossary' : List Term} {t : Term} :
      Declared glossary → Glossary.declare ic mod glossary t = some glossary' → Declared glossary'

variable {ic}

/-! ## The reference name -/

/-- An identifier that is not the ID of a requirement is accepted as a reference name. -/
theorem isTermName_of_form {c : Char} {cs : List Char} (hc : ic.first c = true)
    (hcs : ∀ d ∈ cs, ic.rest d = true) (h : RequirementIdText.readId (.ofList (c :: cs)) = none) :
    isTermName ic (c :: cs) = true := by
  simp only [isTermName, h, isIdent, hc, List.all_eq_true.mpr hcs, Bool.and_self, Option.isNone_none]

/-- A reference name is an identifier, and not the ID of a requirement. -/
theorem form_of_isTermName {cs : List Char} (h : isTermName ic cs = true) :
    (∃ d ds, cs = d :: ds ∧ ic.first d = true ∧ ∀ e ∈ ds, ic.rest e = true) ∧
      RequirementIdText.readId (.ofList cs) = none := by
  match cs with
  | [] => simp [isTermName, isIdent] at h
  | d :: ds =>
    simp only [isTermName, isIdent, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
    exact ⟨⟨d, ds, rfl, h.1.1, h.1.2⟩, h.2⟩

/-- A reference name has no dot. -/
theorem no_dot_of_isTermName (hic : ic.plain) {cs : List Char} (h : isTermName ic cs = true) :
    '.' ∉ cs := by
  intro hdot
  simp only [isTermName, Bool.and_eq_true] at h
  have := TraceCommentText.isPlain_of_isIdent hic h.1 _ hdot
  simp [isPlain] at this

/-- A reference name has no `«` and no `»`, when these are not among the characters of an identifier. -/
theorem no_quote_of_isTermName (hic : ∀ q ∈ ['«', '»'], ic.first q = false ∧ ic.rest q = false)
    {cs : List Char} (h : isTermName ic cs = true) : '«' ∉ cs ∧ '»' ∉ cs := by
  obtain ⟨⟨d, ds, rfl, hd, hds⟩, -⟩ := form_of_isTermName h
  have no (q : Char) (hq : q ∈ ['«', '»']) : q ∉ d :: ds := by
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [(hic _ hq).1] at hd
    · simpa [(hic _ hq).2] using hds _ hmem
  exact ⟨no _ (by simp), no _ (by simp)⟩

/-- A term whose reference name has another form is not declared. -/
theorem declare_of_not_isTermName {mod : String} {glossary : List Term} {t : Term}
    (h : isTermName ic t.name.toList = false) : declare ic mod glossary t = none := by
  simp [declare, h]

/-! ## The declaration -/

/-- A term is not declared in another module than the one of the glossary. -/
theorem declare_of_other_module {mod : String} {glossary : List Term} {t : Term}
    (h : mod ≠ "Requirements.Glossary") : declare ic mod glossary t = none := by
  simp [declare, glossaryModule, h]

/-- A reference name that is already declared is not declared again. -/
theorem declare_of_declared {mod : String} {glossary : List Term} {t : Term}
    (h : t.name ∈ names glossary) : declare ic mod glossary t = none := by
  simp [declare, h]

/-- References are resolved exactly when each names a term that is declared. -/
theorem resolves_iff {glossary : List Term} {refs : List String} :
    resolves glossary refs = true ↔ ∀ r ∈ refs, r ∈ names glossary := by
  simp [resolves]

/-- A term whose definition refers to a term that is not declared before it is not declared. -/
theorem declare_of_unresolved {mod : String} {glossary : List Term} {t : Term} {r : String}
    (hr : r ∈ t.refs) (h : r ∉ names glossary) : declare ic mod glossary t = none := by
  have : resolves glossary t.refs ≠ true := fun h' => h (resolves_iff.mp h' r hr)
  simp [declare, this]

/-- What a declaration that is accepted gives: the glossary with the term as its latest. -/
theorem eq_of_declare {mod : String} {glossary glossary' : List Term} {t : Term}
    (h : declare ic mod glossary t = some glossary') :
    glossary' = t :: glossary ∧ t.name ∉ names glossary ∧ ∀ r ∈ t.refs, r ∈ names glossary := by
  unfold declare at h
  split at h
  · rename_i hc
    exact ⟨(Option.some.inj h).symm, hc.2.2.1, resolves_iff.mp hc.2.2.2⟩
  · simp at h

/-- No two terms of a glossary have the same reference name. -/
theorem nodup_names {glossary : List Term} (h : Declared ic glossary) : (names glossary).Nodup := by
  induction h with
  | empty => simp [names]
  | declare _ hd ih =>
    obtain ⟨rfl, hn, -⟩ := eq_of_declare hd
    exact List.nodup_cons.mpr ⟨hn, ih⟩

/-- Every reference in the definition of a term of a glossary names a term of the glossary. -/
theorem refs_declared {glossary : List Term} (h : Declared ic glossary) :
    ∀ t ∈ glossary, ∀ r ∈ t.refs, r ∈ names glossary := by
  induction h with
  | empty => simp
  | declare _ hd ih =>
    obtain ⟨rfl, -, hr⟩ := eq_of_declare hd
    intro t ht r hrt
    rcases List.mem_cons.mp ht with rfl | ht
    · exact List.mem_cons_of_mem _ (hr r hrt)
    · exact List.mem_cons_of_mem _ (ih t ht r hrt)

end Glossary

end

section
open Glossary TraceCommentText

formalizes REQ_007.accepts_name
  as ∀ (ic : IdentChars) (c : Char) (cs : List Char), ic.first c = true → (∀ d ∈ cs, ic.rest d = true) →
    RequirementIdText.readId (.ofList (c :: cs)) = none → isTermName ic (c :: cs) = true
  with isTermName_of_form
formalizes REQ_007.rejects_other_name
  as ∀ (ic : IdentChars) (cs : List Char), isTermName ic cs = true →
    (∃ d ds, cs = d :: ds ∧ ic.first d = true ∧ ∀ e ∈ ds, ic.rest e = true) ∧
      RequirementIdText.readId (.ofList cs) = none
  with form_of_isTermName
formalizes REQ_007.rejects_other_name
  as ∀ (ic : IdentChars), ic.plain → ∀ cs : List Char, isTermName ic cs = true → '.' ∉ cs
  with no_dot_of_isTermName
formalizes REQ_007.rejects_other_name
  as ∀ (ic : IdentChars), (∀ q ∈ ['«', '»'], ic.first q = false ∧ ic.rest q = false) →
    ∀ cs : List Char, isTermName ic cs = true → '«' ∉ cs ∧ '»' ∉ cs
  with no_quote_of_isTermName
formalizes REQ_007.rejects_other_name
  as ∀ (ic : IdentChars) (mod : String) (glossary : List Term) (t : Term),
    isTermName ic t.name.toList = false → declare ic mod glossary t = none
  with declare_of_not_isTermName
formalizes REQ_007.in_glossary
  as ∀ (ic : IdentChars) (mod : String) (glossary : List Term) (t : Term),
    mod ≠ "Requirements.Glossary" → declare ic mod glossary t = none
  with declare_of_other_module
formalizes REQ_007.declared_once
  as ∀ (ic : IdentChars) (mod : String) (glossary : List Term) (t : Term),
    t.name ∈ names glossary → declare ic mod glossary t = none
  with declare_of_declared
formalizes REQ_007.declared_once
  as ∀ (ic : IdentChars) (glossary : List Term), Declared ic glossary → (names glossary).Nodup
  with nodup_names
formalizes REQ_007.unresolved
  as ∀ (glossary : List Term) (refs : List String),
    resolves glossary refs = true ↔ ∀ r ∈ refs, r ∈ names glossary
  with resolves_iff
formalizes REQ_007.unresolved
  as ∀ (ic : IdentChars) (mod : String) (glossary : List Term) (t : Term) (r : String),
    r ∈ t.refs → r ∉ names glossary → declare ic mod glossary t = none
  with declare_of_unresolved

end
