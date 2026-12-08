module

public import Kukw.TraceLink
public import Requirements.Req

/-!
# Spec: the text of requirement IDs

The number of the next ID and how an ID is written, as Lean functions on natural
numbers and strings. The model `RequirementIds` treats numbers as an abstract
total order; this module fixes them as the natural numbers from `1`, and gives
the text that `kukw next-id` prints. The tests of the implementation check the
claim of each theorem with representative values.

Which acceptance criterion of `REQ_001` each theorem formalizes is listed in the
module doc of `Specs.RequirementIds`.
-/

public section

namespace RequirementIdText

/-- The digits of the number of an ID: its decimal digits, padded with leading zeros to three. -/
@[expose] def numberDigits (n : Nat) : List Char :=
  List.replicate (3 - (Nat.toDigits 10 n).length) '0' ++ Nat.toDigits 10 n

/-- The number of an ID as text, such as `001` or `1000`. -/
@[expose] def numberText (n : Nat) : String :=
  .ofList (numberDigits n)

/-- An ID as text: the prefix of its area, an underscore and its number, such as `REQ_001`. -/
@[expose] def idText (area : String) (n : Nat) : String :=
  area ++ "_" ++ numberText n

/-- The number of the next ID of an area whose IDs have the numbers `used`. -/
@[expose] def nextNumber (used : List Nat) : Nat :=
  used.foldr max 0 + 1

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
theorem idText_nextNumber_nil (area : String) : idText area (nextNumber []) = area ++ "_001" := by
  simp [idText, nextNumber_nil, numberText_one, String.append_assoc]

/-- Different numbers of the same area give different IDs. -/
theorem idText_injective {area : String} {n m : Nat} (h : idText area n = idText area m) : n = m := by
  have h := congrArg String.toList h
  simp [idText] at h
  exact numberText_injective (String.toList_inj.mp h)

end RequirementIdText

end

open RequirementIdText in
formalizes REQ_001 with
  lt_nextNumber, nextNumber_le, nextNumber_nil, isDigit_of_mem_numberText, ofDigitChars_numberText,
  numberText_injective, length_numberText_of_lt, numberText_of_le, numberText_one, numberText_999,
  numberText_1000, idText_nextNumber_nil, idText_injective
