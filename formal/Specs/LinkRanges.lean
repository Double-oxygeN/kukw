module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.TraceComments
public import Specs.TraceCommentText

/-!
# Spec: the range of code that a trace link comment covers

Which lines of a file of the implementation or the tests a `kukw:` comment
covers, and what `kukw check-links` reports about them, as Lean functions on the
lines of the file. It formalizes `TRACE_008`. The tests of the implementation
check the claim of each theorem with representative values.

A line is blank, a trace link comment with its indentation, or code, which is
every other line, also one with another comment. `lineOf` states how the text of
a line is read, with `TraceCommentText.read` for the text of the comment. Which
files are read and how a file is split into lines (`TRACE_005.reads_comments`), that
the characters that start a line comment are not blank (`PROJ_002.rejects_other_code`),
what the error of a comment of a wrong form says (`TRACE_004.malformed_message`), and
the report (`TRACE_008.report`) are at the boundary of the spec.

A line is named by its index in the file, from 0. `range` is computed from the
lines after the comment; `range_spec` states it by what is in the range and what
is after it, without this computation.

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `TRACE_008`.
-/

public section

namespace LinkRanges

open TraceComments (Link)

/-! ## The lines of a file -/

/-- A line of a file of the implementation or the tests. -/
inductive Line where
  /-- A line of whitespace alone. -/
  | blank
  /-- A line that is neither blank nor a trace link comment. -/
  | code
  /-- A trace link comment, with its indentation, and how it is read: a trace link, or the error of its form. -/
  | comment (indentation : Nat) (read : Except String Link)

/-- The lines that a comment covers: the indices of the first and the last one. -/
structure Range where
  /-- The index of the first line, that of the comment. -/
  first : Nat
  /-- The index of the last line. -/
  last : Nat

/--
The line with the text `text`, in a file whose line comments start with `start`:
`error` is what the error of a comment of a wrong form says.
-/
@[expose] def lineOf (ic : TraceCommentText.IdentChars) (error : List Char → String) (start text : List Char) : Line :=
  let rest := text.dropWhile TraceCommentText.isSpace
  if rest = [] then .blank
  else if start <+: rest then
    match TraceCommentText.read ic (rest.drop start.length) with
    | none => .code
    | some (.ok l) => .comment (text.takeWhile TraceCommentText.isSpace).length (.ok l)
    | some (.error _) => .comment (text.takeWhile TraceCommentText.isSpace).length (.error (error (rest.drop start.length)))
  else .code

/-! ## The range of a comment -/

/-- Whether the line `l` is a trace link comment whose indentation is at most `n`, which ends the range of a comment with the indentation `n`. -/
@[expose] def Line.bounds (n : Nat) : Line → Bool
  | .comment m _ => m ≤ n
  | _ => false

/-- How many of the lines `ls` after a comment with the indentation `n` it covers. -/
@[expose] def reach (n : Nat) : List Line → Nat
  | [] => 0
  | .blank :: ls => if reach n ls = 0 then 0 else reach n ls + 1
  | l :: ls => if l.bounds n then 0 else reach n ls + 1

/-- The range of the comment at the index `i` of the lines `ls`. -/
@[expose] def range (ls : List Line) (i : Nat) : Range :=
  match ls[i]? with
  | some (.comment n _) => ⟨i, i + reach n (ls.drop (i + 1))⟩
  | _ => ⟨i, i⟩

/-- Whether the line at the index `i` is a comment that starts a range: not `end`. -/
@[expose] def starts (ls : List Line) (i : Nat) (n : Nat) : Prop :=
  ∃ r, ls[i]? = some (.comment n r) ∧ r ≠ .ok .rangeEnd

/-! ## What the check reports -/

/-- What the check reports, with the index of the comment. -/
inductive Problem where
  /-- A `kukw: end` that ends no range. -/
  | uselessEnd (i : Nat)
  /-- A link whose range has no code. -/
  | noCode (i : Nat)

/-- Whether the line `l` is `kukw: end`. -/
@[expose] def Line.isEnd : Line → Bool
  | .comment _ (.ok .rangeEnd) => true
  | _ => false

/-- Whether the line `l` is a well-formed trace link comment other than `kukw: end`. -/
@[expose] def Line.isLink : Line → Bool
  | .comment _ (.ok .rangeEnd) => false
  | .comment _ (.ok _) => true
  | _ => false

/-- Whether the line `l` is code. -/
@[expose] def Line.isCode : Line → Bool
  | .code => true
  | _ => false

/--
The indentations of the ranges that are open after the lines `ls`, when those in
`opened` are open before them: a comment ends the ranges with the same or a
deeper indentation, and starts one of its own, unless it is `end`.
-/
@[expose] def openAfter (opened : List Nat) : List Line → List Nat
  | [] => opened
  | .comment n r :: ls =>
    let rest := opened.filter (· < n)
    openAfter (if (Line.comment n r).isEnd then rest else n :: rest) ls
  | _ :: ls => openAfter opened ls

/-- Whether the line at the index `i` is a `kukw: end` that ends no range. -/
@[expose] def isUselessEnd (ls : List Line) (i : Nat) : Bool :=
  match ls[i]? with
  | some (.comment n (.ok .rangeEnd)) => (openAfter [] (ls.take i)).all (· < n)
  | _ => false

/-- Whether the line at the index `i` is a link whose range has no code. -/
@[expose] def hasNoCode (ls : List Line) (i : Nat) : Bool :=
  (ls[i]?.any Line.isLink) &&
    !((ls.take ((range ls i).last + 1)).drop (range ls i).first).any Line.isCode

/-- What the check reports for the lines `ls` of a file, in their order. -/
@[expose] def problems (ls : List Line) : List Problem :=
  (List.range ls.length).flatMap fun i =>
    if isUselessEnd ls i then [.uselessEnd i] else if hasNoCode ls i then [.noCode i] else []

/-- The comments of the lines `ls` of the file `file`, as `TraceComments` sees them, in their order, each at its file and its range. -/
@[expose] def comments (file : String) (ls : List Line) : List (TraceComments.Comment (String × Range)) :=
  (List.range ls.length).filterMap fun i =>
    match (ls[i]? : Option Line) with
    | some (.comment _ r) => some ⟨(file, range ls i), some r⟩
    | _ => none

/-! ## The indentation of a comment -/

/-- Text of whitespace followed by a character that is not whitespace is split between the two. -/
theorem takeWhile_dropWhile_spaces {ws cs : List Char} (hw : ∀ c ∈ ws, TraceCommentText.isSpace c = true)
    (hc : ∀ c ∈ cs.head?, TraceCommentText.isSpace c = false) :
    (ws ++ cs).takeWhile TraceCommentText.isSpace = ws ∧ (ws ++ cs).dropWhile TraceCommentText.isSpace = cs := by
  induction ws with
  | nil => cases cs <;> simp_all
  | cons w ws ih =>
    have := ih fun c h => hw c (List.mem_cons_of_mem _ h)
    simp [hw w (List.mem_cons_self ..), this.1, this.2]

/-- A trace link comment after whitespace is a comment whose indentation is the number of the characters of the whitespace. -/
theorem lineOf_comment {ic : TraceCommentText.IdentChars} {error : List Char → String} {start ws rest : List Char}
    {r : Except Unit Link} (hne : start ≠ []) (hs : TraceCommentText.noSpace start)
    (hw : ∀ c ∈ ws, TraceCommentText.isSpace c = true) (hr : TraceCommentText.read ic rest = some r) :
    lineOf ic error start (ws ++ (start ++ rest)) = .comment ws.length (r.mapError fun _ => error rest) := by
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h₁, h₂⟩ := takeWhile_dropWhile_spaces (cs := (c :: cs) ++ rest) hw
    (by simpa using hs c (List.mem_cons_self ..))
  simp only [lineOf, h₁, h₂]
  rw [ite_eq_right (by simp), ite_eq_left (List.prefix_append ..), List.drop_left, hr]
  cases r <;> rfl

/-- A line that is a comment is whitespace, as many characters as its indentation, then the characters that start a line comment. -/
theorem indentation_of_lineOf {ic : TraceCommentText.IdentChars} {error : List Char → String} {start text : List Char}
    {n : Nat} {r : Except String Link} (h : lineOf ic error start text = .comment n r) :
    ∃ ws rest, text = ws ++ (start ++ rest) ∧ (∀ c ∈ ws, TraceCommentText.isSpace c = true) ∧ ws.length = n := by
  have key : start <+: text.dropWhile TraceCommentText.isSpace ∧
      (text.takeWhile TraceCommentText.isSpace).length = n := by
    simp only [lineOf] at h
    split at h
    · cases h
    · split at h
      · rename_i hp
        split at h
        · cases h
        · cases h; exact ⟨hp, rfl⟩
        · cases h; exact ⟨hp, rfl⟩
      · cases h
  obtain ⟨⟨rest, hrest⟩, hn⟩ := key
  exact ⟨text.takeWhile TraceCommentText.isSpace, rest,
    by rw [hrest, List.takeWhile_append_dropWhile],
    fun c hc => List.all_eq_true.mp List.all_takeWhile c hc, hn⟩

/-! ## What the range of a comment is -/

/-- The last of the lines that a comment covers after its own is not blank. -/
theorem reach_last (n : Nat) : ∀ ls : List Line, reach n ls = 0 ∨ ∃ l, ls[reach n ls - 1]? = some l ∧ l ≠ .blank
  | [] => .inl rfl
  | l :: ls => by
    have ih := reach_last n ls
    cases l with
    | blank =>
      by_cases h : reach n ls = 0
      · simp [reach, h]
      · right
        obtain ⟨l, hl, hb⟩ := ih.resolve_left h
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h
        exact ⟨l, by simpa [reach, hm] using hl, hb⟩
    | code =>
      right
      rcases Nat.eq_zero_or_pos (reach n ls) with h | h
      · exact ⟨.code, by simp [reach, Line.bounds, h], by simp⟩
      · obtain ⟨l, hl, hb⟩ := ih.resolve_left (by omega)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
        exact ⟨l, by simpa [reach, Line.bounds, hm] using hl, hb⟩
    | comment m r =>
      by_cases hb : m ≤ n
      · simp [reach, Line.bounds, hb]
      · right
        rcases Nat.eq_zero_or_pos (reach n ls) with h | h
        · exact ⟨.comment m r, by simp [reach, Line.bounds, hb, h], by simp⟩
        · obtain ⟨l, hl, hb'⟩ := ih.resolve_left (by omega)
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h)
          exact ⟨l, by simpa [reach, Line.bounds, hb, hk] using hl, hb'⟩

/-- None of the lines that a comment covers after its own ends its range. -/
theorem reach_inside (n : Nat) : ∀ (ls : List Line) (k : Nat) (l : Line), k < reach n ls → ls[k]? = some l →
    l.bounds n = false
  | [], _, _, h, _ => by simp [reach] at h
  | l :: ls, k, l', h, hl => by
    have hl0 : l.bounds n = false := by
      cases l with
      | blank => rfl
      | code => rfl
      | comment m r =>
        by_contra hb
        simp only [Bool.not_eq_false] at hb
        simp [reach, hb] at h
    have hr : reach n (l :: ls) ≤ reach n ls + 1 := by
      cases l <;> simp only [reach] <;> split <;> omega
    cases k with
    | zero => simp at hl; exact hl ▸ hl0
    | succ k => exact reach_inside n ls k l' (by omega) (by simpa using hl)

/-- A line after those that a comment covers is blank, or has a comment before it, or is one, that ends the range. -/
theorem reach_after (n : Nat) : ∀ (ls : List Line) (k : Nat) (l : Line), reach n ls ≤ k → ls[k]? = some l →
    l ≠ .blank → ∃ j b, j ≤ k ∧ ls[j]? = some b ∧ b.bounds n = true
  | [], _, _, _, hl, _ => by simp at hl
  | l :: ls, k, l', h, hl, hb => by
    by_cases hl0 : l.bounds n = true
    · exact ⟨0, l, by omega, by simp, hl0⟩
    · cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
        subst hl
        cases l with
        | blank => exact absurd rfl hb
        | code => simp [reach, Line.bounds] at h
        | comment m r => simp [reach, hl0] at h
      | succ k =>
        have hr : reach n ls ≤ k := by
          cases l with
          | blank =>
            simp only [reach] at h
            split at h <;> omega
          | code => simp [reach, Line.bounds] at h; omega
          | comment m r => simp [reach, hl0] at h; omega
        obtain ⟨j, b, hj, hb₁, hb₂⟩ := reach_after n ls k l' hr (by simpa using hl) hb
        exact ⟨j + 1, b, by omega, by simpa using hb₁, hb₂⟩

/--
The range of a comment starts at the comment and ends at a line that is not
blank. No comment in it, after the first line, has the same or a lesser
indentation, and every line after it that is not blank comes after such a
comment, or is one.
-/
theorem range_spec {ls : List Line} {i n : Nat} {r : Except String Link} (h : ls[i]? = some (.comment n r)) :
    (range ls i).first = i ∧ i ≤ (range ls i).last ∧ (∃ l, ls[(range ls i).last]? = some l ∧ l ≠ .blank) ∧
      (∀ k l, i < k → k ≤ (range ls i).last → ls[k]? = some l → l.bounds n = false) ∧
      ∀ k l, (range ls i).last < k → ls[k]? = some l → l ≠ .blank →
        ∃ j b, i < j ∧ j ≤ k ∧ ls[j]? = some b ∧ b.bounds n = true := by
  have hr : range ls i = ⟨i, i + reach n (ls.drop (i + 1))⟩ := by simp [range, h]
  have hd (k : Nat) : (ls.drop (i + 1))[k]? = ls[i + 1 + k]? := List.getElem?_drop
  rw [hr]
  refine ⟨rfl, by simp, ?_, ?_, ?_⟩
  · rcases reach_last n (ls.drop (i + 1)) with h0 | ⟨l, hl, hb⟩
    · exact ⟨_, by simpa [h0] using h, by simp⟩
    · by_cases h0 : reach n (ls.drop (i + 1)) = 0
      · exact ⟨_, by simpa [h0] using h, by simp⟩
      · rw [hd] at hl
        refine ⟨l, ?_, hb⟩
        rw [← hl]
        congr 1
        simp only
        omega
  · intro k l hik hk hl
    simp only at hk
    refine reach_inside n (ls.drop (i + 1)) (k - (i + 1)) l (by omega) ?_
    rw [hd, ← hl]
    congr 1
    omega
  · intro k l hk hl hb
    simp only at hk
    obtain ⟨j, b, hj, hb₁, hb₂⟩ := reach_after n (ls.drop (i + 1)) (k - (i + 1)) l (by omega)
      (by rw [hd, ← hl]; congr 1; omega) hb
    exact ⟨i + 1 + j, b, by omega, by omega, by rw [← hd]; exact hb₁, hb₂⟩

/-! ## What the check reports -/

/-- The ranges that are open after some lines: those open before them that no comment among them ends, and those that a comment among them starts and no later one ends. -/
theorem mem_openAfter {m : Nat} : ∀ {ls : List Line} {opened : List Nat},
    m ∈ openAfter opened ls ↔ (m ∈ opened ∧ ∀ (k : Nat) b, ls[k]? = some b → b.bounds m = false) ∨
      ∃ j, starts ls j m ∧ ∀ k b, j < k → ls[k]? = some b → b.bounds m = false
  | [], opened => by simp [openAfter, starts]
  | l :: ls, opened => by
    -- What the first line and the lines after it say about each index.
    have hall : (∀ (k : Nat) b, (l :: ls)[k]? = some b → b.bounds m = false) ↔
        l.bounds m = false ∧ ∀ (k : Nat) b, ls[k]? = some b → b.bounds m = false := by
      constructor
      · exact fun h => ⟨h 0 l (by simp), fun k b hb => h (k + 1) b (by simpa using hb)⟩
      · rintro ⟨h₀, h⟩ (_ | k) b hb
        · simp at hb; exact hb ▸ h₀
        · exact h k b (by simpa using hb)
    have hex : (∃ j, starts (l :: ls) j m ∧ ∀ k b, j < k → (l :: ls)[k]? = some b → b.bounds m = false) ↔
        (starts (l :: ls) 0 m ∧ ∀ (k : Nat) b, ls[k]? = some b → b.bounds m = false) ∨
          ∃ j, starts ls j m ∧ ∀ k b, j < k → ls[k]? = some b → b.bounds m = false := by
      constructor
      · rintro ⟨_ | j, hs, h⟩
        · exact .inl ⟨hs, fun k b hb => h (k + 1) b (by omega) (by simpa using hb)⟩
        · exact .inr ⟨j, by simpa [starts] using hs, fun k b hk hb => h (k + 1) b (by omega) (by simpa using hb)⟩
      · rintro (⟨hs, h⟩ | ⟨j, hs, h⟩)
        · refine ⟨0, hs, ?_⟩
          rintro (_ | k) b hk hb
          · omega
          · exact h k b (by simpa using hb)
        · refine ⟨j + 1, by simpa [starts] using hs, ?_⟩
          rintro (_ | k) b hk hb
          · omega
          · exact h k b (by omega) (by simpa using hb)
    rw [hall, hex]
    cases l with
    | blank => simp [openAfter, mem_openAfter, starts, Line.bounds]
    | code => simp [openAfter, mem_openAfter, starts, Line.bounds]
    | comment n r =>
      have hs : starts (.comment n r :: ls) 0 m ↔ n = m ∧ (Line.comment n r).isEnd = false := by
        simp only [starts, List.getElem?_cons_zero, Option.some.injEq, Line.comment.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩, hne⟩
          refine ⟨rfl, ?_⟩
          unfold Line.isEnd
          split
          · rename_i h; cases h; exact absurd rfl hne
          · rfl
        · rintro ⟨rfl, he⟩
          exact ⟨r, ⟨rfl, rfl⟩, by rintro rfl; simp [Line.isEnd] at he⟩
      rw [hs]
      simp only [openAfter, mem_openAfter, Line.bounds, decide_eq_false_iff_not, Nat.not_le]
      cases he : (Line.comment n r).isEnd
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_filter, decide_eq_true_eq, and_true]
        constructor
        · rintro (⟨rfl | ⟨h, hn⟩, hb⟩ | h)
          · exact .inr (.inl ⟨rfl, hb⟩)
          · exact .inl ⟨h, hn, hb⟩
          · exact .inr (.inr h)
        · rintro (⟨h, hn, hb⟩ | ⟨rfl, hb⟩ | h)
          · exact .inl ⟨.inr ⟨h, hn⟩, hb⟩
          · exact .inl ⟨.inl rfl, hb⟩
          · exact .inr h
      · simp only [↓reduceIte, List.mem_filter, decide_eq_true_eq, Bool.true_eq_false, and_false, false_and, false_or,
          and_assoc]

/-- The index of a problem is that of a line that the check reports. -/
theorem mem_problems {ls : List Line} {p : Problem} :
    p ∈ problems ls ↔ (∃ i, isUselessEnd ls i = true ∧ p = .uselessEnd i) ∨
      ∃ i, hasNoCode ls i = true ∧ p = .noCode i := by
  have lt {i : Nat} (h : ls[i]? ≠ none) : i < ls.length := by
    by_contra hn
    exact h (List.getElem?_eq_none (by omega))
  simp only [problems, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, -, h⟩
    split at h
    · exact .inl ⟨i, by assumption, by simpa using h⟩
    · split at h
      · exact .inr ⟨i, by assumption, by simpa using h⟩
      · simp at h
  · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩)
    · exact ⟨i, lt (by rintro hn; simp [isUselessEnd, hn] at h), by simp [h]⟩
    · refine ⟨i, lt (by rintro hn; simp [hasNoCode, hn] at h), ?_⟩
      have hu : isUselessEnd ls i = false := by
        unfold isUselessEnd
        split
        · rename_i hl
          simp [hasNoCode, hl, Line.isLink] at h
        · rfl
      simp [h, hu]

/--
A `kukw: end` is reported exactly when each comment before it that starts a
range has a lesser indentation, or its range was ended by another comment
between the two.
-/
theorem uselessEnd_mem_problems {ls : List Line} {i : Nat} :
    .uselessEnd i ∈ problems ls ↔ ∃ n, ls[i]? = some (.comment n (.ok .rangeEnd)) ∧
      ∀ j m, j < i → starts ls j m → m < n ∨ ∃ k b, j < k ∧ k < i ∧ ls[k]? = some b ∧ b.bounds m = true := by
  have ht {k : Nat} (h : k < i) : (ls.take i)[k]? = ls[k]? := by simp [h]
  have lt {k : Nat} {b : Line} (h : (ls.take i)[k]? = some b) : k < i := by
    by_contra hn
    simp [List.getElem?_take, hn] at h
  have hu : isUselessEnd ls i = true ↔ ∃ n, ls[i]? = some (.comment n (.ok .rangeEnd)) ∧
      ∀ m ∈ openAfter [] (ls.take i), m < n := by
    unfold isUselessEnd
    split
    · rename_i n h
      simp [h]
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨n, hn, -⟩
      exact h n hn
  simp only [mem_problems, Problem.uselessEnd.injEq, reduceCtorEq, and_false, exists_false, or_false, exists_eq_right',
    hu]
  refine exists_congr fun n => and_congr_right fun _ => ?_
  constructor
  · intro h j m hj hs
    by_cases hb : ∃ k b, j < k ∧ k < i ∧ ls[k]? = some b ∧ b.bounds m = true
    · exact .inr hb
    · refine .inl (h m (mem_openAfter.mpr (.inr ⟨j, by simpa [starts, ht hj] using hs, fun k b hk hl => ?_⟩)))
      have hki := lt hl
      by_contra hc
      exact hb ⟨k, b, hk, hki, by rw [← ht hki, hl], by simpa using hc⟩
  · intro h m hm
    rcases mem_openAfter.mp hm with ⟨h', -⟩ | ⟨j, hs, hb⟩
    · simp at h'
    · have hj : j < i := by obtain ⟨r, hr, -⟩ := hs; exact lt hr
      refine (h j m hj (by simpa [starts, ht hj] using hs)).resolve_right ?_
      rintro ⟨k, b, hk, hki, hl, hc⟩
      have := hb k b hk (by rw [ht hki, hl])
      simp [this] at hc

/-- A comment is reported for lack of code exactly when it is well formed and not `kukw: end`, and no line of its range is code. -/
theorem noCode_mem_problems {ls : List Line} {i : Nat} :
    .noCode i ∈ problems ls ↔ (∃ n l, ls[i]? = some (.comment n (.ok l)) ∧ l ≠ .rangeEnd) ∧
      ∀ k, (range ls i).first ≤ k → k ≤ (range ls i).last → ls[k]? ≠ some .code := by
  have hlink : ls[i]?.any Line.isLink = true ↔ ∃ n l, ls[i]? = some (.comment n (.ok l)) ∧ l ≠ .rangeEnd := by
    cases h : ls[i]? with
    | none => simp
    | some l =>
      cases l with
      | blank => simp [Line.isLink]
      | code => simp [Line.isLink]
      | comment n r =>
        cases r with
        | error e => simp [Line.isLink]
        | ok l =>
          cases l with
          | rangeEnd => simp [Line.isLink]
          | _ => exact ⟨fun _ => ⟨n, _, rfl, by simp⟩, fun _ => rfl⟩
  have hcode : (((ls.take ((range ls i).last + 1)).drop (range ls i).first).any Line.isCode = false) ↔
      ∀ k, (range ls i).first ≤ k → k ≤ (range ls i).last → ls[k]? ≠ some .code := by
    rw [List.any_eq_false]
    constructor
    · intro h k hf hl hk
      refine h .code (List.mem_iff_getElem?.mpr ⟨k - (range ls i).first, ?_⟩) rfl
      rw [List.getElem?_drop, List.getElem?_take, ite_eq_left (by omega), ← hk]
      congr 1
      omega
    · intro h l hl
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hl
      rw [List.getElem?_drop, List.getElem?_take] at hk
      split at hk
      · cases l with
        | code => exact absurd hk (h _ (by omega) (by omega))
        | _ => simp [Line.isCode]
      · cases hk
  simp only [mem_problems, Problem.noCode.injEq, reduceCtorEq, and_false, exists_false, false_or, exists_eq_right',
    hasNoCode, Bool.and_eq_true, Bool.not_eq_true', hlink, hcode]

/-! ## The comments with their ranges -/

/-- The comments of a file are its lines that are comments, each at its file and its range. -/
theorem mem_comments {file : String} {ls : List Line} {c : TraceComments.Comment (String × Range)} :
    c ∈ comments file ls ↔ ∃ i n r, ls[i]? = some (.comment n r) ∧ c = ⟨(file, range ls i), some r⟩ := by
  simp only [comments, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, -, h⟩
    split at h
    · exact ⟨i, _, _, by assumption, (Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨i, n, r, h, rfl⟩
    refine ⟨i, ?_, by simp [h]⟩
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at h
    cases h

end LinkRanges

end

section
open TraceComments LinkRanges

formalizes link_range with Range

formalizes TRACE_008.range
  as ∀ (ls : List Line) (i n : Nat) (r : Except String Link), ls[i]? = some (.comment n r) →
    (range ls i).first = i ∧ i ≤ (range ls i).last ∧ (∃ l, ls[(range ls i).last]? = some l ∧ l ≠ .blank) ∧
      (∀ k l, i < k → k ≤ (range ls i).last → ls[k]? = some l → l.bounds n = false) ∧
      ∀ k l, (range ls i).last < k → ls[k]? = some l → l ≠ .blank →
        ∃ j b, i < j ∧ j ≤ k ∧ ls[j]? = some b ∧ b.bounds n = true
  with range_spec

formalizes TRACE_008.indentation
  as ∀ (ic : TraceCommentText.IdentChars) (error : List Char → String) (start ws rest : List Char)
      (r : Except Unit Link),
    start ≠ [] → TraceCommentText.noSpace start → (∀ c ∈ ws, TraceCommentText.isSpace c = true) →
      TraceCommentText.read ic rest = some r →
      lineOf ic error start (ws ++ (start ++ rest)) = .comment ws.length (r.mapError fun _ => error rest)
  with lineOf_comment
formalizes TRACE_008.indentation
  as ∀ (ic : TraceCommentText.IdentChars) (error : List Char → String) (start text : List Char) (n : Nat)
      (r : Except String Link),
    lineOf ic error start text = .comment n r →
      ∃ ws rest, text = ws ++ (start ++ rest) ∧ (∀ c ∈ ws, TraceCommentText.isSpace c = true) ∧ ws.length = n
  with indentation_of_lineOf

formalizes TRACE_008.useless_end
  as ∀ (ls : List Line) (i : Nat),
    .uselessEnd i ∈ problems ls ↔ ∃ n, ls[i]? = some (.comment n (.ok .rangeEnd)) ∧
      ∀ j m, j < i → starts ls j m → m < n ∨ ∃ k b, j < k ∧ k < i ∧ ls[k]? = some b ∧ b.bounds m = true
  with uselessEnd_mem_problems

formalizes TRACE_008.no_code
  as ∀ (ls : List Line) (i : Nat),
    .noCode i ∈ problems ls ↔ (∃ n l, ls[i]? = some (.comment n (.ok l)) ∧ l ≠ .rangeEnd) ∧
      ∀ k, (range ls i).first ≤ k → k ≤ (range ls i).last → ls[k]? ≠ some .code
  with noCode_mem_problems

end
