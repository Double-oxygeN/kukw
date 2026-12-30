module

public import Kukw.TraceLink
public import Requirements.Req

/-!
# Spec: the text of requirement IDs

The number of the next ID, how an ID is written, and how it is read, as Lean
functions on natural numbers and strings. The model `RequirementIds` treats
areas and numbers as abstract types; this module fixes the prefixes of areas
as text and the numbers as the natural numbers from `1`. It gives the text that
`kukw next-id` prints, and the area and the number that the requirement
commands read from an ID. How the ID is printed (`REQ_001.prints_id`) and what the
error for another form says (`REQ_004.form_message`) are at the boundary of the spec.

The links at the end of the module state, for each theorem that formalizes an
acceptance criterion of `REQ_001` or `REQ_004`, the proposition that it proves.
The other theorems, `prefixChar_ne_underscore`, `ne_underscore_of_isAreaPrefix`
and `takeWhile_dropWhile_underscore`, are lemmas of these proofs, and `idText_eq` restates the definition of `idText`. The tests of
the implementation check the claim of each linked theorem with representative
values; the lemmas are checked only through the theorems whose proofs use them.
-/

public section

namespace RequirementIdText

/-- The digits of the number of an ID: its decimal digits, padded with leading zeros to three. -/
@[expose] def numberDigits (n : Nat) : List Char :=
  List.replicate (3 - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n

/-- The number of an ID as text, such as `001` or `1000`. -/
@[expose] def numberText (n : Nat) : String :=
  .ofList (numberDigits n)

/-- The number of the next ID of an area whose IDs have the numbers `used`. -/
@[expose] def nextNumber (used : List Nat) : Nat :=
  used.foldr max 0 + 1

/-- Whether `c` is an upper-case letter from `A` to `Z`. -/
@[expose] def isPrefixLetter (c : Char) : Bool :=
  'A' ≤ c && c ≤ 'Z'

/-- Whether `c` is a decimal digit from `0` to `9`. -/
@[expose] def isPrefixDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Whether the text `area` is accepted as the prefix of an area: an upper-case letter, followed by upper-case letters and digits. -/
@[expose] def isAreaPrefix (area : String) : Bool :=
  match area.toList with
  | c :: cs => isPrefixLetter c && cs.all fun d => isPrefixLetter d || isPrefixDigit d
  | [] => false

/-- The prefix of an area, such as `REQ`. The variables of this type are named `area`, because the prefix stands for its area in an ID. -/
abbrev AreaPrefix := { area : String // isAreaPrefix area = true }

/-- An ID as text: the prefix of its area, an underscore and its number, such as `REQ_001`. -/
@[expose] def idText (area : AreaPrefix) (n : Nat) : String :=
  area.1 ++ "_" ++ numberText n

/--
Reads the ID `s`: its area and its number. The text up to the first underscore
is the prefix of the area, and the text after it is the number, which is read
only if it is written as `numberText` writes it, from `1`.
-/
@[expose] def readId (s : String) : Option (AreaPrefix × Nat) :=
  let area := s.toList.takeWhile (· != '_')
  match s.toList.dropWhile (· != '_') with
  | '_' :: digits =>
    let n := Nat.ofDigitChars 10 digits 0
    if h : isAreaPrefix (.ofList area) = true then
      if numberText n == .ofList digits && 1 ≤ n then some (⟨.ofList area, h⟩, n) else none
    else
      none
  | _ => none

/-! ## The next number -/

/-- The next number is greater than every number used. -/
theorem lt_nextNumber {used : List Nat} {m : Nat} (h : m ∈ used) : m < nextNumber used := by
  induction used with
  | nil => cases h
  | cons x xs ih =>
    simp only [nextNumber, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- The next number is the least number from `1` that is greater than every number used: gaps are not filled. -/
theorem nextNumber_le {used : List Nat} {k : Nat} (h : ∀ m ∈ used, m < k) (hk : 1 ≤ k) :
    nextNumber used ≤ k := by
  induction used with
  | nil => simp [nextNumber]; omega
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    simp only [nextNumber, List.foldr_cons] at this ⊢
    omega

/-- With no number used, the next number is `1`. -/
theorem nextNumber_nil : nextNumber [] = 1 := rfl

/-! ## The text of a number -/

/-- The text of a number has only decimal digits. -/
theorem isDigit_of_mem_numberText {n : Nat} {c : Char} (h : c ∈ (numberText n).toList) : c.isDigit := by
  simp only [numberText, String.toList_ofList, numberDigits, List.mem_append, List.mem_replicate] at h
  rcases h with ⟨_, rfl⟩ | h
  · decide
  · exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

/-- The digits of the text of a number, read as a decimal number, give the number: the zeros are leading. -/
theorem ofDigitChars_numberText (n : Nat) : Nat.ofDigitChars 10 (numberText n).toList 0 = n := by
  simp [numberText, numberDigits, Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero,
    Nat.ofDigitChars_ten_toDigits]

/-- Different numbers have different texts. -/
theorem numberText_injective {n m : Nat} (h : numberText n = numberText m) : n = m := by
  rw [← ofDigitChars_numberText n, ← ofDigitChars_numberText m, h]

/-- A number below `1000` is written with exactly three digits. -/
theorem length_numberText_of_lt {n : Nat} (h : n < 1000) : (numberText n).length = 3 := by
  have := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 3) (by decide) (by decide)).mpr
    (by simpa using h)
  simp [numberText, numberDigits]
  omega

/-- A number from `100` is written as its decimal digits, without a leading zero: `1000` follows `999`. -/
theorem numberText_of_le {n : Nat} (h : 100 ≤ n) : numberText n = toString n := by
  have : ¬ (Nat.toDigits 10 n).length ≤ 2 := by
    rw [Nat.length_toDigits_le_iff (by decide) (by decide)]
    omega
  have h3 : 3 - (Nat.toDigits 10 n).length = 0 := by omega
  simp [numberText, numberDigits, h3]
  exact Nat.repr_eq_ofList_toDigits.symm

/-- `1` is written `001`. -/
theorem numberText_one : numberText 1 = "001" := by
  rw [← String.toList_inj]
  simp [numberText, numberDigits, Nat.toDigits_eq_ite]
/-- `999` is written `999`. -/
theorem numberText_999 : numberText 999 = "999" := by
  rw [← String.toList_inj]
  simp [numberText, numberDigits, Nat.toDigits_eq_ite]
/-- `1000`, the number after `999`, is written `1000`. -/
theorem numberText_1000 : numberText 1000 = "1000" := by
  rw [← String.toList_inj]
  simp [numberText, numberDigits, Nat.toDigits_eq_ite]

/-! ## IDs -/

/-- The first ID of an area is numbered `001`. -/
theorem idText_nextNumber_nil (area : AreaPrefix) : idText area (nextNumber []) = area.1 ++ "_001" := by
  simp [idText, nextNumber_nil, numberText_one, String.append_assoc]

/-- An ID is the prefix of its area, an underscore and its number. -/
theorem idText_eq (area : AreaPrefix) (n : Nat) : idText area n = area.1 ++ "_" ++ numberText n := rfl

/-- Different numbers of the same area give different IDs. -/
theorem idText_injective {area : AreaPrefix} {n m : Nat} (h : idText area n = idText area m) : n = m := by
  have h := congrArg String.toList h
  simp [idText] at h
  exact numberText_injective (String.toList_inj.mp h)

/-! ## Reading an ID -/

/-- A letter or a digit of a prefix is not an underscore. -/
theorem prefixChar_ne_underscore {c : Char}
    (h : (isPrefixLetter c || isPrefixDigit c) = true) : c ≠ '_' := by
  rintro rfl; revert h; decide

/-- A prefix has no underscore, so an ID splits at its first underscore into its prefix and its number. -/
theorem ne_underscore_of_isAreaPrefix {area : String} (h : isAreaPrefix area = true) :
    ∀ c ∈ area.toList, c ≠ '_' := by
  unfold isAreaPrefix at h
  split at h
  · rename_i c cs hcs
    rw [hcs]
    intro d hd
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact prefixChar_ne_underscore (by simp [h.1])
    · exact prefixChar_ne_underscore (h.2 d hd)
  · simp at h

/-- A text with no underscore before an underscore is split there. -/
theorem takeWhile_dropWhile_underscore {l₁ l₂ : List Char} (h : ∀ a ∈ l₁, a ≠ '_') :
    (l₁ ++ '_' :: l₂).takeWhile (· != '_') = l₁ ∧
      (l₁ ++ '_' :: l₂).dropWhile (· != '_') = '_' :: l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    have := ih (fun b hb => h b (by simp [hb]))
    simp_all

/-- A prefix is an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`. -/
theorem isAreaPrefix_iff (area : String) :
    isAreaPrefix area = true ↔ ∃ c cs, area.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
      ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9') := by
  unfold isAreaPrefix
  split
  · rename_i c cs hcs
    simp only [hcs, List.cons.injEq, isPrefixLetter, isPrefixDigit]
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
      exact ⟨c, cs, ⟨rfl, rfl⟩, h.1, h.2⟩
    · rintro ⟨c', cs', ⟨rfl, rfl⟩, h1, h2⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
      exact ⟨h1, h2⟩
  · rename_i hcs
    simp [hcs]

/-- A text of an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`, is a prefix. -/
theorem isAreaPrefix_of_form {area : String}
    (h : ∃ c cs, area.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
      ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9')) :
    ∃ p : AreaPrefix, p.1 = area :=
  ⟨⟨area, (isAreaPrefix_iff area).mpr h⟩, rfl⟩

/-- A prefix is an upper-case letter from `A` to `Z`, followed by such letters and the digits `0` to `9`: any other text is not a prefix. -/
theorem form_of_isAreaPrefix (area : AreaPrefix) :
    ∃ c cs, area.1.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
      ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9') :=
  (isAreaPrefix_iff area.1).mp area.2

/-- The ID of a number from `1` of an area with a prefix is read as its area and its number: `requirement` accepts the ID that `kukw next-id` shows. -/
theorem readId_idText {area : AreaPrefix} {n : Nat} (hn : 1 ≤ n) :
    readId (idText area n) = some (area, n) := by
  have hl : (idText area n).toList = area.1.toList ++ '_' :: (numberText n).toList := by
    simp [idText]
  obtain ⟨ht, hd⟩ := takeWhile_dropWhile_underscore (l₂ := (numberText n).toList)
    (ne_underscore_of_isAreaPrefix area.2)
  simp only [readId, hl, ht, hd, ofDigitChars_numberText, String.ofList_toList, area.2, hn]
  simp

/-- A text that is read as an area and a number is the ID of that number of that area, and the number is from `1`. -/
theorem idText_readId {s : String} {area : AreaPrefix} {n : Nat} (h : readId s = some (area, n)) :
    s = idText area n ∧ 1 ≤ n := by
  unfold readId at h
  split at h
  · rename_i digits hd
    simp only at h
    split at h
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        obtain ⟨hnum, hn⟩ := hc
        refine ⟨?_, hn⟩
        rw [← String.toList_inj]
        have := List.takeWhile_append_dropWhile (p := (· != '_')) (l := s.toList)
        rw [hd] at this
        simp [idText, hnum, this]
      · simp at h
    · simp at h
  · simp at h

/-- Two texts that are read as the same area and number are the same: an area and a number have one ID. -/
theorem readId_eq {s t : String} {p : AreaPrefix × Nat} (hs : readId s = some p) (ht : readId t = some p) :
    s = t := by
  obtain ⟨area, n⟩ := p
  rw [(idText_readId hs).1, (idText_readId ht).1]

/-- The ID of a number from `1` of an area with a prefix differs from every text that is read as another area or another number: an ID shown for an unused number is not the text of a used one. -/
theorem idText_ne_of_readId {s : String} {area a : AreaPrefix} {n m : Nat} (hs : readId s = some (a, m))
    (hn : 1 ≤ n) (hne : (area, n) ≠ (a, m)) :
    idText area n ≠ s := by
  intro h
  subst h
  rw [readId_idText hn] at hs
  exact hne (Option.some.inj hs)

end RequirementIdText

end

section
open RequirementIdText

formalizes area_prefix with AreaPrefix

formalizes REQ_001.shows_next
  as ∀ (used : List Nat) (m : Nat), m ∈ used → m < nextNumber used
  with lt_nextNumber
formalizes REQ_001.shows_next
  as ∀ (used : List Nat) (k : Nat), (∀ m ∈ used, m < k) → 1 ≤ k → nextNumber used ≤ k
  with nextNumber_le
formalizes REQ_001.shows_next as nextNumber [] = 1 with nextNumber_nil
formalizes REQ_001.shows_next
  as ∀ area : AreaPrefix, idText area (nextNumber []) = area.1 ++ "_001"
  with idText_nextNumber_nil
formalizes REQ_001.shows_next
  as ∀ (area : AreaPrefix) (n : Nat), 1 ≤ n → readId (idText area n) = some (area, n)
  with readId_idText

formalizes REQ_001.fresh
  as ∀ (area : AreaPrefix) (n m : Nat), idText area n = idText area m → n = m
  with idText_injective
formalizes REQ_001.fresh
  as ∀ (s : String) (area a : AreaPrefix) (n m : Nat), readId s = some (a, m) → 1 ≤ n →
    (area, n) ≠ (a, m) → idText area n ≠ s
  with idText_ne_of_readId

formalizes REQ_004.accepts_prefix
  as ∀ area : String, (∃ c cs, area.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
    ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9')) → ∃ p : AreaPrefix, p.1 = area
  with isAreaPrefix_of_form
formalizes REQ_004.rejects_other_prefix
  as ∀ area : AreaPrefix, ∃ c cs, area.1.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
    ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9')
  with form_of_isAreaPrefix
formalizes REQ_004.accepts_prefix
  as ∀ area : String, isAreaPrefix area = true ↔ ∃ c cs, area.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
    ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9')
  with isAreaPrefix_iff
formalizes REQ_004.rejects_other_prefix
  as ∀ area : String, isAreaPrefix area = true ↔ ∃ c cs, area.toList = c :: cs ∧ ('A' ≤ c ∧ c ≤ 'Z') ∧
    ∀ d ∈ cs, ('A' ≤ d ∧ d ≤ 'Z') ∨ ('0' ≤ d ∧ d ≤ '9')
  with isAreaPrefix_iff

formalizes REQ_004.accepts_id
  as ∀ (area : AreaPrefix) (n : Nat), 1 ≤ n → readId (idText area n) = some (area, n)
  with readId_idText
formalizes REQ_004.accepts_id as numberText 1 = "001" with numberText_one
formalizes REQ_004.accepts_id
  as ∀ (n : Nat) (c : Char), c ∈ (numberText n).toList → c.isDigit
  with isDigit_of_mem_numberText
formalizes REQ_004.accepts_id
  as ∀ n : Nat, Nat.ofDigitChars 10 (numberText n).toList 0 = n
  with ofDigitChars_numberText
formalizes REQ_004.accepts_id
  as ∀ n m : Nat, numberText n = numberText m → n = m
  with numberText_injective
formalizes REQ_004.accepts_id
  as ∀ n : Nat, n < 1000 → (numberText n).length = 3
  with length_numberText_of_lt
formalizes REQ_004.accepts_id as ∀ n : Nat, 100 ≤ n → numberText n = toString n with numberText_of_le
formalizes REQ_004.accepts_id as numberText 999 = "999" with numberText_999
formalizes REQ_004.accepts_id as numberText 1000 = "1000" with numberText_1000
formalizes REQ_004.rejects_other_id
  as ∀ (s : String) (area : AreaPrefix) (n : Nat), readId s = some (area, n) → s = idText area n ∧ 1 ≤ n
  with idText_readId
formalizes REQ_004.rejects_other_id
  as ∀ (s t : String) (p : AreaPrefix × Nat), readId s = some p → readId t = some p → s = t
  with readId_eq

end
