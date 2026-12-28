module

public import Kukw.TraceLink
public import Requirements.Trace
public import Specs.RequirementIdText
public import Specs.TraceComments

/-!
# Spec: the text of a trace link comment

How the text of a line comment of the implementation or the tests is read as a
trace link, as a Lean function on its characters: which texts are trace links,
which forms are accepted and what each is read into, and that every other form
is read into an error. A trace link is a link of `TraceComments`. It formalizes
`TRACE_004`.

What an error says (`TRACE_004.malformed_message`), which characters start a line
comment (`TRACE_005.reads_comments`) and how a requirement ID is read
(`RequirementIdText.readId`) are at the boundary of the spec, and so are the characters
of an identifier of Lean, `Lean.isIdFirst` and `Lean.isIdRest`: the spec takes them as
`IdentChars`, and assumes only that whitespace, commas, semicolons and dots are not
among them.

`text` writes a trace link in one form, with no whitespace around the commas
and one space after the kind, after the semicolon and after the word before the
declarations. `read_text` states that this form is read into the link, and
`valid_of_read` and `strip_body_of_read` that any text read into a link is, but
for the case of the marker and for whitespace, the form of the link: any other
form is read into an error (`read_eq_error`).

`read_eq_rangeEnd_iff` states that `end` alone, and nothing else, is read into
the end of the ranges of links.

The links at the end of the module state, for each theorem that formalizes an
acceptance criterion of `TRACE_004`, `read_eq_none_iff`, `read_text`,
`read_eq_rangeEnd_iff`,
`strip_body_of_read`, `valid_of_read` and `read_eq_error`, the proposition that
it proves. The other theorems are lemmas of these proofs: about whitespace, the
characters of the items, lists of items, words, and the parts of a trace link,
in the sections from "Whitespace" on. The tests of the implementation check the
claim of each linked theorem with representative values; the lemmas are checked
only through the theorems whose proofs use them.
-/

public section

namespace TraceCommentText

open TraceComments (Link)

/-! ## Reading a text -/

/-- Whether `c` is whitespace, which is skipped around words and items. -/
@[expose] def isSpace (c : Char) : Bool := c.isWhitespace

/-- `cs` without the whitespace at its start and at its end. -/
@[expose] def trim (cs : List Char) : List Char :=
  ((cs.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- `cs` without any whitespace. -/
@[expose] def strip (cs : List Char) : List Char :=
  cs.filter (!isSpace ·)

/-- The marker that starts a trace link, in lower case: `kukw:`. -/
@[expose] def marker : List Char := ['k', 'u', 'k', 'w', ':']

/-- The characters that an identifier starts with and continues with, such as `Lean.isIdFirst` and `Lean.isIdRest`. -/
structure IdentChars where
  /-- Whether an identifier may start with the character, such as `Lean.isIdFirst`. -/
  first : Char → Bool
  /-- Whether an identifier may continue with the character, such as `Lean.isIdRest`. -/
  rest : Char → Bool

variable (ic : IdentChars)

/-- Whether `cs` is an identifier without escapes, such as `shows_next`. -/
@[expose] def isIdent : List Char → Bool
  | c :: cs => ic.first c && cs.all ic.rest
  | [] => false

/-- The first word of `cs`, after its leading whitespace, and the rest of it, without whitespace around it. -/
@[expose] def splitWord (cs : List Char) : List Char × List Char :=
  let t := trim cs
  (t.takeWhile (!isSpace ·), trim (t.dropWhile (!isSpace ·)))

/-- The items of `cs`, separated by commas and read with `read`, each without whitespace around it: none when `cs` is empty, or an item is empty or is not read. -/
@[expose] def readList {α : Type} (read : List Char → Option α) (cs : List Char) : Option (List α) :=
  if cs = [] then none else
    (cs.splitOn ',').mapM fun item => if trim item = [] then none else read (trim item)

/-- Whether `cs` has the form of the reference name of a term, such as `used_id`: an identifier that is not a requirement ID. -/
@[expose] def isTerm (cs : List Char) : Bool :=
  isIdent ic cs && (RequirementIdText.readId (.ofList cs)).isNone

/-- The reference name of a term. -/
@[expose] def readTerm (cs : List Char) : Option String :=
  if isTerm ic cs then some (.ofList cs) else none

/-- An acceptance criterion, such as `REQ_001.shows_next`: a requirement ID, a dot and an identifier. -/
@[expose] def readCriterion (cs : List Char) : Option (String × String) :=
  match cs.splitOn '.' with
  | [id, name] =>
    if (RequirementIdText.readId (.ofList id)).isSome && isIdent ic name then some (.ofList id, .ofList name)
    else none
  | _ => none

/-- Whether `cs` is the full name of a declaration: identifiers separated by dots, such as `RequirementIdText.lt_nextNumber`. -/
@[expose] def isName (cs : List Char) : Bool :=
  (cs.splitOn '.').all (isIdent ic)

/-- The full name of a declaration. -/
@[expose] def readName (cs : List Char) : Option String :=
  if isName ic cs then some (.ofList cs) else none

/-- The declarations after the semicolon `tail`, if there is one: the word `word`, then the full names. -/
@[expose] def readDeclarations (word : List Char) : Option (List Char) → Option (List String)
  | none => some []
  | some tail =>
    let (w, ds) := splitWord tail
    if w = word then readList (readName ic) ds else none

/--
The trace link that the text `body` after the marker is read into, or `none` when
its form is not accepted. The references after `implements` are all criteria, or
all terms. After `end` comes nothing.
-/
@[expose] def readBody (body : List Char) : Option Link := do
  let (head, tail) ← match body.splitOn ';' with
    | [head] => some (head, none)
    | [head, tail] => some (head, some tail)
    | _ => none
  let (kind, refs) := splitWord head
  if kind = "implements".toList then
    match readList (readCriterion ic) refs with
    | some crs => return .implements crs (← readDeclarations ic "follows".toList tail)
    | none => return .implementsTerms (← readList (readTerm ic) refs) (← readDeclarations ic "follows".toList tail)
  else if kind = "tests".toList then
    return .tests (← readList (readCriterion ic) refs) (← readDeclarations ic "checks".toList tail)
  else if kind = "end".toList then
    if refs = [] ∧ tail = none then some .rangeEnd else none
  else none

/-- The text of `text` after the marker, without the whitespace around the text. -/
@[expose] def body (text : List Char) : List Char :=
  (trim text).drop marker.length

/-- Whether `text` starts with the marker, without regard to case, after leading whitespace. -/
@[expose] def startsWithMarker (text : List Char) : Bool :=
  ((trim text).take marker.length).map Char.toLower == marker

/--
How the text of a line comment, without the characters that start the comment,
is read: `none` when it is not a trace link, or the trace link, or an error.
-/
@[expose] def read (text : List Char) : Option (Except Unit Link) :=
  if startsWithMarker text then
    some (match readBody ic (body text) with
      | some l => .ok l
      | none => .error ())
  else none

/-! ## The form of a trace link -/

/-- Whether `d` is the full name of a declaration. -/
@[expose] def isDeclaration (d : String) : Prop :=
  isName ic d.toList = true

/-- Whether `l` has the form of a trace link: at least one reference, each a criterion or each a term, and declarations with full names, or `end`. -/
@[expose] def valid : Link → Prop
  | .implements cs ds =>
    cs ≠ [] ∧ (∀ c ∈ cs, (RequirementIdText.readId c.1).isSome ∧ isIdent ic c.2.toList) ∧
      ∀ d ∈ ds, isDeclaration ic d
  | .implementsTerms ts ds =>
    ts ≠ [] ∧ (∀ t ∈ ts, isTerm ic t.toList) ∧ ∀ d ∈ ds, isDeclaration ic d
  | .tests cs ds =>
    cs ≠ [] ∧ (∀ c ∈ cs, (RequirementIdText.readId c.1).isSome ∧ isIdent ic c.2.toList) ∧
      ∀ d ∈ ds, isDeclaration ic d
  | .rangeEnd => True

/-- Items separated by commas. -/
@[expose] def commas (items : List (List Char)) : List Char :=
  [','].intercalate items

/-- A criterion as text: the ID, a dot and the name. -/
@[expose] def criterionText (c : String × String) : List Char :=
  c.1.toList ++ '.' :: c.2.toList

/-- The declarations `ds` after the word `word` and a semicolon, or nothing when there are none. -/
@[expose] def declarationsText (word : List Char) (ds : List String) : List Char :=
  if ds = [] then [] else ';' :: ' ' :: (word ++ ' ' :: commas (ds.map String.toList))

/-- The trace link `l` as text, in one form. -/
@[expose] def text : Link → List Char
  | .implements cs ds =>
    "kukw: implements ".toList ++ commas (cs.map criterionText) ++ declarationsText "follows".toList ds
  | .implementsTerms ts ds =>
    "kukw: implements ".toList ++ commas (ts.map String.toList) ++ declarationsText "follows".toList ds
  | .tests cs ds =>
    "kukw: tests ".toList ++ commas (cs.map criterionText) ++ declarationsText "checks".toList ds
  | .rangeEnd => "kukw: end".toList

/-! ## Whitespace -/

/-- Whether `cs` has no whitespace. -/
@[expose] def noSpace (cs : List Char) : Prop :=
  ∀ c ∈ cs, isSpace c = false

/-- Dropping the characters of `p` from text whose first character is not one of them leaves the text. -/
theorem dropWhile_of_head {p : Char → Bool} {cs : List Char} (h : ∀ c ∈ cs.head?, p c = false) :
    cs.dropWhile p = cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [h c rfl]

/-- Text without whitespace is its own trimmed text. -/
theorem trim_of_noSpace {cs : List Char} (h : noSpace cs) : trim cs = cs := by
  have hd : cs.dropWhile isSpace = cs := dropWhile_of_head fun c hc => h c (List.mem_of_mem_head? hc)
  have hr : cs.reverse.dropWhile isSpace = cs.reverse :=
    dropWhile_of_head fun c hc => h c (List.mem_reverse.mp (List.mem_of_mem_head? hc))
  simp [trim, hd, hr]

/-- Text that starts and ends without whitespace is its own trimmed text. -/
theorem trim_of_ends {cs : List Char} (hh : ∀ c ∈ cs.head?, isSpace c = false)
    (hl : ∀ c ∈ cs.getLast?, isSpace c = false) : trim cs = cs := by
  have hd : cs.dropWhile isSpace = cs := dropWhile_of_head hh
  have hr : cs.reverse.dropWhile isSpace = cs.reverse :=
    dropWhile_of_head fun c hc => hl c (by simpa [List.head?_reverse] using hc)
  simp [trim, hd, hr]

/-- Removing the whitespace of two texts one after the other removes it from each. -/
theorem strip_append (a b : List Char) : strip (a ++ b) = strip a ++ strip b := by
  simp [strip]

/-- Text without whitespace is its own text without whitespace. -/
theorem strip_of_noSpace {cs : List Char} (h : noSpace cs) : strip cs = cs := by
  simp only [noSpace] at h
  simpa [strip, List.filter_eq_self] using h

/-- Text of whitespace alone is nothing without whitespace. -/
theorem strip_of_spaces {cs : List Char} (h : ∀ c ∈ cs, isSpace c = true) : strip cs = [] := by
  simp [strip, List.filter_eq_nil_iff]
  exact h

/-- Trimming removes only whitespace. -/
theorem strip_trim (cs : List Char) : strip (trim cs) = strip cs := by
  have h1 := List.takeWhile_append_dropWhile (p := isSpace) (l := cs)
  have h2 := List.takeWhile_append_dropWhile (p := isSpace) (l := (cs.dropWhile isSpace).reverse)
  have hs1 : strip (cs.takeWhile isSpace) = [] :=
    strip_of_spaces fun c hc => List.all_eq_true.mp List.all_takeWhile c hc
  have hs2 : strip ((cs.dropWhile isSpace).reverse.takeWhile isSpace) = [] :=
    strip_of_spaces fun c hc => List.all_eq_true.mp List.all_takeWhile c hc
  have hrev (l : List Char) : strip l.reverse = (strip l).reverse := by simp [strip, List.filter_reverse]
  calc strip (trim cs)
      = (strip ((cs.dropWhile isSpace).reverse.dropWhile isSpace)).reverse := by
        rw [trim, hrev]
    _ = (strip (cs.dropWhile isSpace).reverse).reverse := by
        conv => rhs; rw [← h2]
        rw [strip_append, hs2, List.nil_append]
    _ = strip (cs.dropWhile isSpace) := by rw [hrev, List.reverse_reverse]
    _ = strip cs := by
        conv => rhs; rw [← h1]
        rw [strip_append, hs1, List.nil_append]

/-! ## Characters -/

/-- Whether `c` is neither whitespace nor a separator of a trace link: a comma, a semicolon or a dot. -/
@[expose] def isPlain (c : Char) : Bool :=
  !isSpace c && c != ',' && c != ';' && c != '.'

/-- A character that is not plain is whitespace or a separator. -/
theorem eq_of_not_isPlain {c : Char} (h : isPlain c = false) :
    c = ' ' ∨ c = '\t' ∨ c = '\r' ∨ c = '\n' ∨ c = ',' ∨ c = ';' ∨ c = '.' := by
  simp only [isPlain, isSpace, Char.isWhitespace, Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.or_eq_true, decide_eq_true_eq, bne_eq_false_iff_eq] at h
  simpa only [or_assoc] using h

/-- A character of a requirement ID is plain. -/
theorem isPlain_of_readId {s : String} (h : (RequirementIdText.readId s).isSome) :
    ∀ c ∈ s.toList, isPlain c = true := by
  obtain ⟨⟨area, n⟩, hp⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨rfl, -⟩ := RequirementIdText.idText_readId hp
  obtain ⟨c₀, cs, hcs, h₀, hcs'⟩ := RequirementIdText.form_of_isAreaPrefix area
  intro c hc
  have hc' : c = '_' ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c.isDigit := by
    simp only [RequirementIdText.idText, String.toList_append, List.mem_append, hcs,
      List.mem_cons] at hc
    rcases hc with ((rfl | hc) | hc) | hc
    · exact .inr (.inl h₀)
    · exact (hcs' c hc).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
    · simp at hc; exact .inl hc
    · exact .inr (.inr (.inr (RequirementIdText.isDigit_of_mem_numberText hc)))
  cases hp : isPlain c
  · rcases eq_of_not_isPlain hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hc' (by decide)
  · rfl

/--
Whether neither whitespace nor a separator of a trace link is among the
characters of an identifier: the assumption of the spec about the characters of
an identifier of Lean.
-/
@[expose] def IdentChars.plain : Prop :=
  ∀ c, ic.first c = true ∨ ic.rest c = true → isPlain c = true

variable {ic}

/-- A character of an identifier is plain. -/
theorem isPlain_of_isIdent (hic : ic.plain) {cs : List Char} (h : isIdent ic cs = true) :
    ∀ c ∈ cs, isPlain c = true := by
  match cs, h with
  | c₀ :: cs, h =>
    simp only [isIdent, Bool.and_eq_true, List.all_eq_true] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hic c (.inl h.1)
    · exact hic c (.inr (h.2 c hc))

/-- A character of items joined by a separator is the separator or a character of an item. -/
theorem mem_intercalate {x c : Char} :
    ∀ {ls : List (List Char)}, c ∈ [x].intercalate ls → c = x ∨ ∃ l ∈ ls, c ∈ l
  | [], h => by simp at h
  | [l], h => .inr ⟨l, by simp, by simpa using h⟩
  | l :: l' :: ls, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact .inr ⟨l, by simp, h⟩
    · exact .inl h
    · rcases mem_intercalate h with h | ⟨l'', hl, hc⟩
      · exact .inl h
      · exact .inr ⟨l'', List.mem_cons_of_mem _ hl, hc⟩

/-- A character of the full name of a declaration is a dot or plain. -/
theorem isPlain_of_isName (hic : ic.plain) {cs : List Char} (h : isName ic cs = true) :
    ∀ c ∈ cs, c = '.' ∨ isPlain c = true := by
  intro c hc
  rw [← List.intercalate_splitOn (xs := cs) '.'] at hc
  rcases mem_intercalate hc with h' | ⟨l, hl, hc⟩
  · exact .inl h'
  · exact .inr (isPlain_of_isIdent hic ((List.all_eq_true.mp h) l hl) c hc)

/-! ## Lists of items -/

theorem mapM_eq_some {α : Type} {f : List Char → Option α} {g : α → List Char} :
    ∀ {ys : List α}, (∀ y ∈ ys, f (g y) = some y) → (ys.map g).mapM f = some ys
  | [], _ => rfl
  | y :: ys, h => by
    rw [List.map_cons, List.mapM_cons, h y (List.mem_cons_self ..),
      mapM_eq_some fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

/-- When each item that is read is related by `k` and `g` to its value, so are the lists. -/
theorem map_eq_of_mapM {α β : Type} {f : List Char → Option α} {k : List Char → β} {g : α → β}
    (hf : ∀ x y, f x = some y → k x = g y) :
    ∀ {xs : List (List Char)} {ys : List α}, xs.mapM f = some ys → xs.map k = ys.map g
  | [], ys, h => by
    simp only [List.mapM_nil] at h
    cases h
    rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    simp [hf x y hy, map_eq_of_mapM hf hys']

/-- Each value that a list of items is read into is read from some text. -/
theorem exists_of_mapM {α : Type} {f : List Char → Option α} :
    ∀ {xs : List (List Char)} {ys : List α}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x, f x = some y
  | [], ys, h => by
    simp only [List.mapM_nil] at h
    cases h
    simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, hy⟩
    · exact exists_of_mapM hys' z hz

/-- Removing the whitespace of items joined by a separator that is not whitespace removes it from each item. -/
theorem strip_intercalate {x : Char} (hx : isSpace x = false) :
    ∀ ls : List (List Char), strip ([x].intercalate ls) = [x].intercalate (ls.map strip)
  | [] => rfl
  | [l] => by simp
  | l :: l' :: ls => by
    rw [List.intercalate_cons_cons, List.map_cons, List.map_cons, List.intercalate_cons_cons,
      ← List.map_cons, ← strip_intercalate hx (l' :: ls)]
    simp [strip, hx]

/-- A list of items that are read as `ys`, written as `commas` writes them, is read as `ys`. -/
theorem readList_commas {α : Type} {read : List Char → Option α} {g : α → List Char} {ys : List α}
    (hne : ys ≠ [])
    (h : ∀ y ∈ ys, read (g y) = some y ∧ g y ≠ [] ∧ ∀ c ∈ g y, isSpace c = false ∧ c ≠ ',') :
    readList read (commas (ys.map g)) = some ys := by
  obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc : commas ((y :: ys').map g) ≠ [] := by
    have := (h y (List.mem_cons_self ..)).2.1
    cases ys' <;> simp_all [commas, List.intercalate_cons_cons]
  have hsplit : (commas ((y :: ys').map g)).splitOn ',' = (y :: ys').map g :=
    List.splitOn_intercalate ',' (fun l hl => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
      exact fun hm => ((h z hz).2.2 ',' hm).2 rfl) (by simp)
  simp only [readList, hc, ↓reduceIte, hsplit]
  apply mapM_eq_some
  intro z hz
  have ⟨hr, hne, hs⟩ := h z hz
  have ht : trim (g z) = g z := trim_of_noSpace fun c hc => (hs c hc).1
  simp [ht, hne, hr]

/-- The items of a list that is read as `ys` are, without whitespace, the texts of `ys`. -/
theorem strip_of_readList {α : Type} {read : List Char → Option α} {g : α → List Char}
    (hread : ∀ i y, read i = some y → i = g y ∧ noSpace i) {cs : List Char} {ys : List α}
    (h : readList read cs = some ys) : strip cs = commas (ys.map g) := by
  unfold readList at h
  split at h
  · cases h
  · have hmap := map_eq_of_mapM (k := strip) (g := g) (fun x y hxy => by
      split at hxy
      · cases hxy
      · obtain ⟨hi, hs⟩ := hread _ _ hxy
        rw [← strip_trim, strip_of_noSpace hs, hi]) h
    conv => lhs; rw [← List.intercalate_splitOn (xs := cs) ',']
    rw [strip_intercalate (by decide), hmap, commas]

/-- A list that is read has at least one item, and each item is read from some text. -/
theorem readList_spec {α : Type} {read : List Char → Option α} {cs : List Char} {ys : List α}
    (h : readList read cs = some ys) : ys ≠ [] ∧ ∀ y ∈ ys, ∃ i, read i = some y := by
  unfold readList at h
  split at h
  · cases h
  · refine ⟨?_, fun y hy => ?_⟩
    · have hl := congrArg List.length (map_eq_of_mapM (k := fun _ => ()) (g := fun _ => ())
        (fun _ _ _ => rfl) h)
      simp only [List.length_map] at hl
      intro hys
      rw [hys] at hl
      exact List.splitOn_ne_nil ',' cs (List.length_eq_zero_iff.mp hl)
    · obtain ⟨x, hx⟩ := exists_of_mapM h y hy
      split at hx
      · cases hx
      · exact ⟨_, hx⟩

/-! ## Words -/

theorem isSpace_space : isSpace ' ' = true := rfl

/-- A space at the start of a text does not change the text without its surrounding whitespace. -/
theorem trim_space_cons (cs : List Char) : trim (' ' :: cs) = trim cs := by
  simp [trim, List.dropWhile_cons, isSpace_space]

/-- A word without whitespace, followed by a space, is split at the space. -/
theorem takeWhile_dropWhile_space {w r : List Char} (hw : noSpace w) :
    (w ++ ' ' :: r).takeWhile (!isSpace ·) = w ∧ (w ++ ' ' :: r).dropWhile (!isSpace ·) = ' ' :: r := by
  induction w with
  | nil => simp [isSpace_space]
  | cons c w ih =>
    have hc := hw c (List.mem_cons_self ..)
    have := ih fun d hd => hw d (List.mem_cons_of_mem _ hd)
    simp_all

/-- Text that ends with nonempty text without whitespace does not end with whitespace. -/
theorem getLast_append_noSpace {a r : List Char} (hr : noSpace r) (hne : r ≠ []) :
    ∀ c ∈ (a ++ r).getLast?, isSpace c = false := by
  intro c hc
  obtain ⟨x, hx⟩ : ∃ x, r.getLast? = some x := ⟨r.getLast hne, List.getLast?_eq_some_getLast hne⟩
  rw [List.getLast?_append, hx] at hc
  simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hc
  subst hc
  exact hr _ (List.mem_of_mem_getLast? hx)

/-- A word and the text after it, with a space before each, are split into the word and the text. -/
theorem splitWord_space {w r : List Char} (hw : noSpace w) (hw' : w ≠ []) (hr : noSpace r) (hr' : r ≠ []) :
    splitWord (' ' :: (w ++ ' ' :: r)) = (w, r) := by
  have ht : trim (' ' :: (w ++ ' ' :: r)) = w ++ ' ' :: r := by
    rw [trim_space_cons]
    apply trim_of_ends
    · obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hw'
      simpa using hw x (List.mem_cons_self ..)
    · have := getLast_append_noSpace (a := w ++ [' ']) hr hr'
      simpa using this
  obtain ⟨h1, h2⟩ := takeWhile_dropWhile_space (r := r) hw
  simp only [splitWord, ht, h1, h2, trim_space_cons, trim_of_noSpace hr]

/-- Without whitespace, a text is its first word and the rest of it. -/
theorem strip_splitWord (cs : List Char) : strip cs = (splitWord cs).1 ++ strip (splitWord cs).2 := by
  simp only [splitWord, strip_trim]
  conv => lhs; rw [← strip_trim, ← List.takeWhile_append_dropWhile (p := (!isSpace ·)) (l := trim cs)]
  rw [strip_append]
  congr 1
  apply strip_of_noSpace
  intro c hc
  simpa using List.all_eq_true.mp List.all_takeWhile c hc

/-! ## The text of an item -/

theorem noSpace_commas {ls : List (List Char)} (h : ∀ l ∈ ls, noSpace l) : noSpace (commas ls) := by
  intro c hc
  rcases mem_intercalate hc with rfl | ⟨l, hl, hc⟩
  · rfl
  · exact h l hl c hc

/-- At least one item, each nonempty, joined by commas, is not empty. -/
theorem commas_ne_nil {ls : List (List Char)} (hne : ls ≠ []) (h : ∀ l ∈ ls, l ≠ []) : commas ls ≠ [] := by
  obtain ⟨l, ls, rfl⟩ := List.exists_cons_of_ne_nil hne
  have := h l (List.mem_cons_self ..)
  cases ls <;> simp_all [commas, List.intercalate_cons_cons]

/-- Text of plain characters has no whitespace. -/
theorem noSpace_of_isPlain {cs : List Char} (h : ∀ c ∈ cs, isPlain c = true) : noSpace cs := by
  intro c hc
  have := h c hc
  simp only [isPlain, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1.1.1

/-- The reference name of a term is an identifier. -/
theorem isIdent_of_isTerm {cs : List Char} (h : isTerm ic cs = true) : isIdent ic cs = true := by
  simp only [isTerm, Bool.and_eq_true] at h
  exact h.1

/-- An identifier is not empty. -/
theorem ne_nil_of_isIdent {cs : List Char} (h : isIdent ic cs = true) : cs ≠ [] := by
  rintro rfl
  simp [isIdent] at h

/-- The full name of a declaration is not empty. -/
theorem ne_nil_of_isName {cs : List Char} (h : isName ic cs = true) : cs ≠ [] := by
  rintro rfl
  simp [isName, isIdent] at h

/-- A character of a text whose characters are all plain is not a separator. -/
theorem ne_of_isPlain {c : Char} (h : isPlain c = true) : isSpace c = false ∧ c ≠ ',' ∧ c ≠ ';' ∧ c ≠ '.' := by
  simp only [isPlain, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- A character of the full name of a declaration is not whitespace, a comma or a semicolon. -/
theorem ne_of_isName (hic : ic.plain) {cs : List Char} (h : isName ic cs = true) :
    ∀ c ∈ cs, isSpace c = false ∧ c ≠ ',' ∧ c ≠ ';' := by
  intro c hc
  rcases isPlain_of_isName hic h c hc with rfl | hp
  · exact ⟨rfl, by decide, by decide⟩
  · have := ne_of_isPlain hp
    exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- A criterion as text is split at its dot into the ID and the name. -/
theorem splitOn_criterionText {c : String × String} (hid : ∀ x ∈ c.1.toList, isPlain x = true)
    (hn : ∀ x ∈ c.2.toList, isPlain x = true) :
    (criterionText c).splitOn '.' = [c.1.toList, c.2.toList] := by
  rw [criterionText, List.splitOn_append_cons_self_of_not_mem (fun hm => (ne_of_isPlain (hid _ hm)).2.2.2 rfl),
    List.splitOn_eq_singleton (fun hm => (ne_of_isPlain (hn _ hm)).2.2.2 rfl)]

/-- A character of a criterion as text is not whitespace, a comma or a semicolon. -/
theorem ne_of_criterionText {c : String × String} (hid : ∀ x ∈ c.1.toList, isPlain x = true)
    (hn : ∀ x ∈ c.2.toList, isPlain x = true) :
    ∀ x ∈ criterionText c, isSpace x = false ∧ x ≠ ',' ∧ x ≠ ';' := by
  intro x hx
  simp only [criterionText, List.mem_append, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  · have := ne_of_isPlain (hid x hx); exact ⟨this.1, this.2.1, this.2.2.1⟩
  · exact ⟨rfl, by decide, by decide⟩
  · have := ne_of_isPlain (hn x hx); exact ⟨this.1, this.2.1, this.2.2.1⟩

/-! ## Reading the form of a trace link -/

/-- The text of the trace link `l` after the marker, as `text` writes it. -/
@[expose] def bodyText : Link → List Char
  | .implements cs ds =>
    ' ' :: ("implements".toList ++ ' ' :: commas (cs.map criterionText)) ++ declarationsText "follows".toList ds
  | .implementsTerms ts ds =>
    ' ' :: ("implements".toList ++ ' ' :: commas (ts.map String.toList)) ++ declarationsText "follows".toList ds
  | .tests cs ds =>
    ' ' :: ("tests".toList ++ ' ' :: commas (cs.map criterionText)) ++ declarationsText "checks".toList ds
  | .rangeEnd => " end".toList

/-- The text of a trace link is the marker and the text after it. -/
theorem text_eq (l : Link) : text l = marker ++ bodyText l := by
  cases l <;> simp [text, bodyText, marker]

/-- The declarations after the semicolon, as `declarationsText` writes them. -/
@[expose] def declarationsTail (word : List Char) (ds : List String) : Option (List Char) :=
  if ds = [] then none else some (' ' :: (word ++ ' ' :: commas (ds.map String.toList)))

/-- Text followed by the declarations as `declarationsText` writes them is split at the semicolon into the text and the declarations, if there are any. -/
theorem splitOn_declarationsText {H word : List Char} {ds : List String} (hH : ';' ∉ H) (hw : ';' ∉ word)
    (hds : ∀ d ∈ ds, ';' ∉ d.toList) :
    (H ++ declarationsText word ds).splitOn ';' = H :: (declarationsTail word ds).toList := by
  unfold declarationsText declarationsTail
  split
  · simp [List.splitOn_eq_singleton hH]
  · rw [List.splitOn_append_cons_self_of_not_mem hH]
    have ht : ';' ∉ ' ' :: (word ++ ' ' :: commas (ds.map String.toList)) := by
      intro hm
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with h | h | h | h
      · exact absurd h (by decide)
      · exact hw h
      · exact absurd h (by decide)
      · rcases mem_intercalate h with h | ⟨l, hl, h⟩
        · exact absurd h (by decide)
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
          exact hds d hd h
    simp [List.splitOn_eq_singleton ht]

/-- The declarations as `declarationsText` writes them, after the semicolon, are read into the declarations. -/
theorem readDeclarations_tail (hic : ic.plain) {word : List Char} (hw : noSpace word) (hw' : word ≠ [])
    {ds : List String} (hds : ∀ d ∈ ds, isDeclaration ic d) :
    readDeclarations ic word (declarationsTail word ds) = some ds := by
  unfold declarationsTail
  split
  · rename_i h; subst h; rfl
  · rename_i hne
    have hnames : ∀ d ∈ ds, ∀ c ∈ d.toList, isSpace c = false ∧ c ≠ ',' ∧ c ≠ ';' :=
      fun d hd => ne_of_isName hic (hds d hd)
    have hc : noSpace (commas (ds.map String.toList)) := noSpace_commas fun l hl => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      exact fun c hc => (hnames d hd c hc).1
    have hc' : commas (ds.map String.toList) ≠ [] := commas_ne_nil (by simpa using hne) fun l hl => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      exact ne_nil_of_isName (hds d hd)
    simp only [readDeclarations, splitWord_space hw hw' hc hc', ↓reduceIte]
    apply readList_commas hne
    intro d hd
    refine ⟨?_, ne_nil_of_isName (hds d hd), fun c hc => ⟨(hnames d hd c hc).1, (hnames d hd c hc).2.1⟩⟩
    have : isName ic d.toList = true := hds d hd
    simp [readName, this]

/-- The word `implements` has no whitespace. -/
theorem noSpace_word_implements : noSpace "implements".toList := by
  unfold noSpace; simp (config := { decide := true }) [isSpace]
/-- The word `tests` has no whitespace. -/
theorem noSpace_word_tests : noSpace "tests".toList := by
  unfold noSpace; simp (config := { decide := true }) [isSpace]
/-- The word `follows` has no whitespace. -/
theorem noSpace_word_follows : noSpace "follows".toList := by
  unfold noSpace; simp (config := { decide := true }) [isSpace]
/-- The word `checks` has no whitespace. -/
theorem noSpace_word_checks : noSpace "checks".toList := by
  unfold noSpace; simp (config := { decide := true }) [isSpace]

/-- Terms joined by commas have no whitespace and are not empty. -/
theorem commas_terms (hic : ic.plain) {ts : List String} (hne : ts ≠ []) (hts : ∀ t ∈ ts, isTerm ic t.toList) :
    noSpace (commas (ts.map String.toList)) ∧ commas (ts.map String.toList) ≠ [] :=
  ⟨noSpace_commas fun l hl => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact noSpace_of_isPlain (isPlain_of_isIdent hic (isIdent_of_isTerm (hts t ht))),
    commas_ne_nil (by simpa using hne) fun l hl => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact ne_nil_of_isIdent (isIdent_of_isTerm (hts t ht))⟩

/-- Criteria as text joined by commas have no whitespace and are not empty. -/
theorem commas_criteria (hic : ic.plain) {cs : List (String × String)} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, (RequirementIdText.readId c.1).isSome ∧ isIdent ic c.2.toList) :
    noSpace (commas (cs.map criterionText)) ∧ commas (cs.map criterionText) ≠ [] :=
  ⟨noSpace_commas fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact fun x hx => (ne_of_criterionText (isPlain_of_readId (hcs c hc).1)
        (isPlain_of_isIdent hic (hcs c hc).2) x hx).1,
    commas_ne_nil (by simpa using hne) fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      simp [criterionText]⟩

/-- Criteria as text joined by commas are read into the criteria, and have no semicolon. -/
theorem readList_criteria (hic : ic.plain) {cs : List (String × String)} (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, (RequirementIdText.readId c.1).isSome ∧ isIdent ic c.2.toList) :
    readList (readCriterion ic) (commas (cs.map criterionText)) = some cs ∧
      ';' ∉ commas (cs.map criterionText) := by
  have hid : ∀ c ∈ cs, ∀ x ∈ c.1.toList, isPlain x = true := fun c hc => isPlain_of_readId (hcs c hc).1
  have hn : ∀ c ∈ cs, ∀ x ∈ c.2.toList, isPlain x = true := fun c hc => isPlain_of_isIdent hic (hcs c hc).2
  constructor
  · apply readList_commas hne
    intro c hc
    refine ⟨?_, by simp [criterionText], fun x hx =>
      ⟨(ne_of_criterionText (hid c hc) (hn c hc) x hx).1, (ne_of_criterionText (hid c hc) (hn c hc) x hx).2.1⟩⟩
    simp [readCriterion, splitOn_criterionText (hid c hc) (hn c hc), (hcs c hc).1, (hcs c hc).2]
  · intro h
    rcases mem_intercalate h with h | ⟨l, hl, h⟩
    · exact absurd h (by decide)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact (ne_of_criterionText (hid c hc) (hn c hc) ';' h).2.2 rfl

/-- Terms joined by commas are read into the terms, are not read as criteria, and have no semicolon. -/
theorem readList_terms (hic : ic.plain) {ts : List String} (hne : ts ≠ []) (hts : ∀ t ∈ ts, isTerm ic t.toList) :
    readList (readTerm ic) (commas (ts.map String.toList)) = some ts ∧
      readList (readCriterion ic) (commas (ts.map String.toList)) = none ∧
      ';' ∉ commas (ts.map String.toList) := by
  have hp : ∀ t ∈ ts, ∀ c ∈ t.toList, isPlain c = true :=
    fun t ht => isPlain_of_isIdent hic (isIdent_of_isTerm (hts t ht))
  refine ⟨?_, ?_, ?_⟩
  · apply readList_commas hne
    intro t ht
    refine ⟨by simp [readTerm, hts t ht], ne_nil_of_isIdent (isIdent_of_isTerm (hts t ht)), fun c hc => ?_⟩
    exact ⟨(ne_of_isPlain (hp t ht c hc)).1, (ne_of_isPlain (hp t ht c hc)).2.1⟩
  · obtain ⟨t, ts', rfl⟩ := List.exists_cons_of_ne_nil hne
    have hsplit : (commas ((t :: ts').map String.toList)).splitOn ',' = (t :: ts').map String.toList :=
      List.splitOn_intercalate ',' (fun l hl => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
        exact fun hm => (ne_of_isPlain (hp u hu ',' hm)).2.1 rfl) (by simp)
    have ht := hp t (List.mem_cons_self ..)
    have hdot : t.toList.splitOn '.' = [t.toList] :=
      List.splitOn_eq_singleton fun hm => (ne_of_isPlain (ht '.' hm)).2.2.2 rfl
    have hnone : readCriterion ic (trim t.toList) = none := by
      rw [trim_of_noSpace (noSpace_of_isPlain ht)]
      simp [readCriterion, hdot]
    unfold readList
    rw [hsplit]
    split
    · rfl
    · simp only [List.map_cons, List.mapM_cons, hnone, ite_self, bind, Option.bind]
  · intro h
    rcases mem_intercalate h with h | ⟨l, hl, h⟩
    · exact absurd h (by decide)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact (ne_of_isPlain (hp t ht ';' h)).2.2.1 rfl

/-- The text after the marker of a trace link of the right form is read into the link. -/
theorem readBody_bodyText (hic : ic.plain) {l : Link} (hv : valid ic l) : readBody ic (bodyText l) = some l := by
  have hdecl {ds : List String} (hds : ∀ d ∈ ds, isDeclaration ic d) : ∀ d ∈ ds, ';' ∉ d.toList :=
    fun d hd hm => (ne_of_isName hic (hds d hd) ';' hm).2.2 rfl
  have head {word refs : List Char} (hw : ';' ∉ word) (hr : ';' ∉ refs) : ';' ∉ ' ' :: (word ++ ' ' :: refs) := by
    intro hm
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h | h
    · exact absurd h (by decide)
    · exact hw h
    · exact absurd h (by decide)
    · exact hr h
  cases l with
  | implements cs ds =>
    obtain ⟨hne, hcs, hds⟩ := hv
    obtain ⟨hR, hR'⟩ := commas_criteria hic hne hcs
    obtain ⟨hrefs, hsemi⟩ := readList_criteria hic hne hcs
    have hsplit := splitOn_declarationsText (head (by decide : ';' ∉ "implements".toList) hsemi)
      (by decide : ';' ∉ "follows".toList) (hdecl hds)
    have hdecls := readDeclarations_tail hic noSpace_word_follows (by decide) hds
    have hword := splitWord_space noSpace_word_implements (by decide) hR hR'
    rcases hdt : declarationsTail "follows".toList ds with _ | t <;> rw [hdt] at hsplit hdecls <;>
      (unfold bodyText readBody; rw [hsplit]
       simp only [Option.toList, bind, Option.bind, pure, hword, hrefs, hdecls, ↓reduceIte])
  | implementsTerms ts ds =>
    obtain ⟨hne, hts, hds⟩ := hv
    obtain ⟨hR, hR'⟩ := commas_terms hic hne hts
    obtain ⟨hrefs, hcrit, hsemi⟩ := readList_terms hic hne hts
    have hsplit := splitOn_declarationsText (head (by decide : ';' ∉ "implements".toList) hsemi)
      (by decide : ';' ∉ "follows".toList) (hdecl hds)
    have hdecls := readDeclarations_tail hic noSpace_word_follows (by decide) hds
    have hword := splitWord_space noSpace_word_implements (by decide) hR hR'
    rcases hdt : declarationsTail "follows".toList ds with _ | t <;> rw [hdt] at hsplit hdecls <;>
      (unfold bodyText readBody; rw [hsplit]
       simp only [Option.toList, bind, Option.bind, pure, hword, hrefs, hcrit, hdecls, ↓reduceIte])
  | tests cs ds =>
    obtain ⟨hne, hcs, hds⟩ := hv
    obtain ⟨hR, hR'⟩ := commas_criteria hic hne hcs
    obtain ⟨hrefs, hsemi⟩ := readList_criteria hic hne hcs
    have hkind : ("tests".toList = "implements".toList) = False := by decide
    have hsplit := splitOn_declarationsText (head (by decide : ';' ∉ "tests".toList) hsemi)
      (by decide : ';' ∉ "checks".toList) (hdecl hds)
    have hdecls := readDeclarations_tail hic noSpace_word_checks (by decide) hds
    have hword := splitWord_space noSpace_word_tests (by decide) hR hR'
    rcases hdt : declarationsTail "checks".toList ds with _ | t <;> rw [hdt] at hsplit hdecls <;>
      (unfold bodyText readBody; rw [hsplit]
       simp only [Option.toList, bind, Option.bind, pure, hword, hrefs, hkind, hdecls, ↓reduceIte])
  | rangeEnd =>
    have hsplit : " end".toList.splitOn ';' = [" end".toList] := List.splitOn_eq_singleton (by decide)
    have hword : splitWord " end".toList = ("end".toList, []) := by decide
    have h₁ : ("end".toList = "implements".toList) = False := by decide
    have h₂ : ("end".toList = "tests".toList) = False := by decide
    unfold bodyText readBody
    rw [hsplit]
    simp only [bind, Option.bind, hword, h₁, h₂, ↓reduceIte, and_self]

/-! ## What a text is read into -/

theorem eq_of_splitOn_singleton {sep : Char} {i x : List Char} (h : i.splitOn sep = [x]) : i = x := by
  have := List.intercalate_splitOn (xs := i) sep
  rw [h] at this
  simpa using this.symm

/-- Text that is split into two parts is the parts with the separator between them. -/
theorem eq_of_splitOn_pair {sep : Char} {i x y : List Char} (h : i.splitOn sep = [x, y]) : i = x ++ sep :: y := by
  have := List.intercalate_splitOn (xs := i) sep
  rw [h] at this
  simpa [List.intercalate_cons_cons] using this.symm

/-- A text that is read as a term is the reference name of the term, has no whitespace, and has the form of one. -/
theorem readTerm_spec (hic : ic.plain) {i : List Char} {t : String} (h : readTerm ic i = some t) :
    i = t.toList ∧ noSpace i ∧ isTerm ic t.toList := by
  unfold readTerm at h
  split at h
  · rename_i ht
    cases h
    exact ⟨by simp, noSpace_of_isPlain (isPlain_of_isIdent hic (isIdent_of_isTerm ht)), by simpa using ht⟩
  · cases h

/-- A text that is read as a criterion is the criterion as text, has no whitespace, and has a requirement ID and an identifier. -/
theorem readCriterion_spec (hic : ic.plain) {i : List Char} {c : String × String} (h : readCriterion ic i = some c) :
    i = criterionText c ∧ noSpace i ∧ (RequirementIdText.readId c.1).isSome ∧ isIdent ic c.2.toList := by
  unfold readCriterion at h
  split at h
  · rename_i id name hs
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      have hi := eq_of_splitOn_pair hs
      subst hi
      have hid := isPlain_of_readId hc.1
      have hn := isPlain_of_isIdent hic hc.2
      simp only [String.toList_ofList] at hid
      refine ⟨by simp [criterionText], ?_, hc.1, by simpa using hc.2⟩
      exact fun x hx => (ne_of_criterionText (c := (String.ofList id, String.ofList name))
        (by simpa using hid) (by simpa using hn) x (by simpa [criterionText] using hx)).1
    · cases h
  · cases h

/-- A text that is read as the full name of a declaration is the name and has no whitespace. -/
theorem readName_spec (hic : ic.plain) {i : List Char} {d : String} (h : readName ic i = some d) :
    i = d.toList ∧ noSpace i ∧ isDeclaration ic d := by
  unfold readName at h
  split at h
  · rename_i hn
    cases h
    exact ⟨by simp, fun c hc => (ne_of_isName hic hn c hc).1, by simpa [isDeclaration] using hn⟩
  · cases h

/-- Without whitespace, the declarations after the semicolon are the declarations that they are read into, as `declarationsText` writes them. -/
theorem readDeclarations_spec (hic : ic.plain) {word : List Char} (hw : noSpace word) {tail : Option (List Char)}
    {ds : List String} (h : readDeclarations ic word tail = some ds) :
    (∀ d ∈ ds, isDeclaration ic d) ∧
      strip ((tail.map (';' :: ·)).getD []) = strip (declarationsText word ds) := by
  cases tail with
  | none =>
    cases h
    simp [declarationsText]
  | some t =>
    simp only [readDeclarations] at h
    split at h
    · rename_i hword
      obtain ⟨hne, -⟩ := readList_spec h
      refine ⟨fun d hd => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := (readList_spec h).2 d hd
        exact (readName_spec hic hi).2.2
      · have hds := strip_of_readList (g := String.toList) (fun i d hd => ⟨(readName_spec hic hd).1,
          (readName_spec hic hd).2.1⟩) h
        have hc : noSpace (commas (ds.map String.toList)) := by
          rw [← hds]
          intro c hc
          simpa [strip] using (List.mem_filter.mp hc).2
        have ht := strip_splitWord t
        rw [hword] at ht
        have hcons (x : Char) (hx : isSpace x = false) (l : List Char) : strip (x :: l) = x :: strip l := by
          simp [strip, hx]
        have hsp : strip (' ' :: (word ++ ' ' :: commas (ds.map String.toList))) =
            word ++ commas (ds.map String.toList) := by
          simp only [strip, List.filter_cons, isSpace_space, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, List.filter_append]
          rw [List.filter_eq_self.mpr (by simpa [noSpace] using hw), List.filter_eq_self.mpr (by simpa [noSpace] using hc)]
        simp only [Option.map_some, Option.getD_some, declarationsText, hne, ↓reduceIte,
          hcons ';' (by decide), ht, hds, hsp]
    · cases h

/-- How the text after the marker is read, once it is split at its semicolon into `head` and `tail`. -/
theorem readBody_eq {body head : List Char} {tail : Option (List Char)}
    (hs : body.splitOn ';' = head :: tail.toList) :
    readBody ic body =
      if (splitWord head).1 = "implements".toList then
        match readList (readCriterion ic) (splitWord head).2 with
        | some crs => (readDeclarations ic "follows".toList tail).bind fun ds => some (.implements crs ds)
        | none => (readList (readTerm ic) (splitWord head).2).bind fun ts =>
          (readDeclarations ic "follows".toList tail).bind fun ds => some (.implementsTerms ts ds)
      else if (splitWord head).1 = "tests".toList then
        (readList (readCriterion ic) (splitWord head).2).bind fun cs =>
          (readDeclarations ic "checks".toList tail).bind fun ds => some (.tests cs ds)
      else if (splitWord head).1 = "end".toList then
        if (splitWord head).2 = [] ∧ tail = none then some .rangeEnd else none
      else none := by
  unfold readBody
  rw [hs]
  cases tail <;> rfl

/-- Text without whitespace has no whitespace. -/
theorem noSpace_strip (cs : List Char) : noSpace (strip cs) := by
  intro c hc
  simpa [strip] using (List.mem_filter.mp hc).2

/-- Without whitespace, a word, a space and a text are the word and the text. -/
theorem strip_word_space {w r : List Char} (hw : noSpace w) (hr : noSpace r) :
    strip (' ' :: (w ++ ' ' :: r)) = w ++ r := by
  simp only [strip, List.filter_cons, isSpace_space, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    List.filter_append]
  rw [List.filter_eq_self.mpr (by simpa [noSpace] using hw), List.filter_eq_self.mpr (by simpa [noSpace] using hr)]

/-- A text after the marker that is read into a trace link has the form of a trace link, and is, without whitespace, the text of the link. -/
theorem readBody_spec (hic : ic.plain) {body : List Char} {l : Link} (h : readBody ic body = some l) :
    valid ic l ∧ strip body = strip (bodyText l) := by
  obtain ⟨head, tail, hs⟩ : ∃ (head : List Char) (tail : Option (List Char)),
      body.splitOn ';' = head :: tail.toList := by
    unfold readBody at h
    split at h
    · exact ⟨_, none, by assumption⟩
    · exact ⟨_, some _, by assumption⟩
    · simp [bind, Option.bind] at h
  have hstrip : strip body = strip head ++ strip ((tail.map (';' :: ·)).getD []) := by
    cases tail with
    | none => rw [eq_of_splitOn_singleton hs]; simp [strip]
    | some t => rw [eq_of_splitOn_pair hs, strip_append]; simp
  have hhead := strip_splitWord head
  rw [readBody_eq hs] at h
  split at h
  · rename_i hkind
    split at h
    · rename_i crs hcs
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ds, hds, rfl⟩ := h
      have hR := strip_of_readList (g := criterionText)
        (fun i c hc => ⟨(readCriterion_spec hic hc).1, (readCriterion_spec hic hc).2.1⟩) hcs
      have hD := readDeclarations_spec hic noSpace_word_follows hds
      refine ⟨⟨(readList_spec hcs).1, fun c hc => ?_, hD.1⟩, ?_⟩
      · obtain ⟨i, hi⟩ := (readList_spec hcs).2 c hc
        exact (readCriterion_spec hic hi).2.2
      · have hRn : noSpace (commas (crs.map criterionText)) := hR ▸ noSpace_strip _
        rw [hstrip, hhead, hkind, hR, hD.2, bodyText, strip_append,
          strip_word_space noSpace_word_implements hRn, List.append_assoc]
    · simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ts, hts, ds, hds, rfl⟩ := h
      have hR := strip_of_readList (g := String.toList)
        (fun i t ht => ⟨(readTerm_spec hic ht).1, (readTerm_spec hic ht).2.1⟩) hts
      have hD := readDeclarations_spec hic noSpace_word_follows hds
      refine ⟨⟨(readList_spec hts).1, fun t ht => ?_, hD.1⟩, ?_⟩
      · obtain ⟨i, hi⟩ := (readList_spec hts).2 t ht
        exact (readTerm_spec hic hi).2.2
      · have hRn : noSpace (commas (ts.map String.toList)) := hR ▸ noSpace_strip _
        rw [hstrip, hhead, hkind, hR, hD.2, bodyText, strip_append,
          strip_word_space noSpace_word_implements hRn, List.append_assoc]
  · split at h
    · rename_i hkind
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨cs, hcs, ds, hds, rfl⟩ := h
      have hR := strip_of_readList (g := criterionText)
        (fun i c hc => ⟨(readCriterion_spec hic hc).1, (readCriterion_spec hic hc).2.1⟩) hcs
      have hD := readDeclarations_spec hic noSpace_word_checks hds
      refine ⟨⟨(readList_spec hcs).1, fun c hc => ?_, hD.1⟩, ?_⟩
      · obtain ⟨i, hi⟩ := (readList_spec hcs).2 c hc
        exact (readCriterion_spec hic hi).2.2
      · have hRn : noSpace (commas (cs.map criterionText)) := hR ▸ noSpace_strip _
        rw [hstrip, hhead, hkind, hR, hD.2, bodyText, strip_append,
          strip_word_space noSpace_word_tests hRn, List.append_assoc]
    · split at h
      · rename_i hkind
        split at h
        · rename_i hnone
          cases h
          refine ⟨trivial, ?_⟩
          rw [hstrip, hhead, hkind, hnone.1, hnone.2]
          decide
        · cases h
      · cases h

/-! ## Reading a trace link -/

/-- Full names of declarations joined by commas have no whitespace and are not empty. -/
theorem commas_declarations (hic : ic.plain) {ds : List String} (hne : ds ≠ []) (hds : ∀ d ∈ ds, isDeclaration ic d) :
    noSpace (commas (ds.map String.toList)) ∧ commas (ds.map String.toList) ≠ [] :=
  ⟨noSpace_commas fun l hl => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      exact fun c hc => (ne_of_isName hic (hds d hd) c hc).1,
    commas_ne_nil (by simpa using hne) fun l hl => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
      exact ne_nil_of_isName (hds d hd)⟩

/-- The text of a trace link of the right form ends with an item. -/
theorem text_ends (hic : ic.plain) {l : Link} (hv : valid ic l) :
    ∃ a e, text l = a ++ e ∧ noSpace e ∧ e ≠ [] := by
  cases l with
  | implements cs ds =>
    obtain ⟨hne, hcs, hds⟩ := hv
    by_cases h0 : ds = []
    · exact ⟨"kukw: implements ".toList, _, by simp [text, declarationsText, h0], commas_criteria hic hne hcs⟩
    · exact ⟨"kukw: implements ".toList ++ commas (cs.map criterionText) ++ ';' :: ' ' :: ("follows".toList ++ [' ']),
        _, by simp [text, declarationsText, h0], commas_declarations hic h0 hds⟩
  | implementsTerms ts ds =>
    obtain ⟨hne, hts, hds⟩ := hv
    by_cases h0 : ds = []
    · exact ⟨"kukw: implements ".toList, _, by simp [text, declarationsText, h0], commas_terms hic hne hts⟩
    · exact ⟨"kukw: implements ".toList ++ commas (ts.map String.toList) ++ ';' :: ' ' :: ("follows".toList ++ [' ']),
        _, by simp [text, declarationsText, h0], commas_declarations hic h0 hds⟩
  | tests cs ds =>
    obtain ⟨hne, hcs, hds⟩ := hv
    by_cases h0 : ds = []
    · exact ⟨"kukw: tests ".toList, _, by simp [text, declarationsText, h0], commas_criteria hic hne hcs⟩
    · exact ⟨"kukw: tests ".toList ++ commas (cs.map criterionText) ++ ';' :: ' ' :: ("checks".toList ++ [' ']),
        _, by simp [text, declarationsText, h0], commas_declarations hic h0 hds⟩
  | rangeEnd => exact ⟨"kukw: ".toList, "end".toList, by simp [text], by unfold noSpace; simp (config := { decide := true }) [isSpace], by decide⟩

/-- A trace link of the right form, as `text` writes it, has no whitespace around it. -/
theorem trim_text (hic : ic.plain) {l : Link} (hv : valid ic l) : trim (text l) = text l := by
  obtain ⟨a, e, he, hn, hne⟩ := text_ends hic hv
  apply trim_of_ends
  · rw [text_eq]
    simp [marker, isSpace]
  · rw [he]
    exact getLast_append_noSpace hn hne

/-- The text after the marker of a trace link of the right form, as `text` writes it, is `bodyText`. -/
theorem body_text (hic : ic.plain) {l : Link} (hv : valid ic l) : body (text l) = bodyText l := by
  rw [body, trim_text hic hv, text_eq, List.drop_left]

/-- A text is read into nothing, not even an error, exactly when it does not start with the marker `kukw:`, without regard to case, after leading whitespace: it is then not a trace link. -/
theorem read_eq_none_iff {text : List Char} :
    read ic text = none ↔ ((trim text).take marker.length).map Char.toLower ≠ marker := by
  unfold read startsWithMarker
  split <;> simp_all

/-- A trace link of the right form, written as `text` writes it, is read into its kind, its references and its declarations, in the order written. -/
theorem read_text {l : Link} (hic : ic.plain) (hv : valid ic l) : read ic (text l) = some (.ok l) := by
  have hm : startsWithMarker (text l) = true := by
    unfold startsWithMarker
    rw [trim_text hic hv, text_eq, List.take_left]
    decide
  simp [read, hm, body_text hic hv, readBody_bodyText hic hv]

/-- A text that is read into a trace link has its text after the marker read into it. -/
theorem readBody_of_read {t : List Char} {l : Link} (h : read ic t = some (.ok l)) :
    readBody ic (body t) = some l := by
  unfold read at h
  split at h
  · split at h
    · rename_i l' hl
      simp only [Option.some.injEq, Except.ok.injEq] at h
      rw [hl, h]
    · simp at h
  · simp at h

/-- A text that is read into a trace link names at least one reference, each a criterion or each a term, and declarations with full names, or is `end`. -/
theorem valid_of_read {t : List Char} {l : Link} (hic : ic.plain) (h : read ic t = some (.ok l)) : valid ic l :=
  (readBody_spec hic (readBody_of_read h)).1

/-- A text that is read into a trace link is, after the marker and without whitespace, the text of the link: any other form is not read into a link. -/
theorem strip_body_of_read {t : List Char} {l : Link} (hic : ic.plain) (h : read ic t = some (.ok l)) :
    strip (body t) = strip (body (text l)) := by
  have := readBody_spec hic (readBody_of_read h)
  rw [this.2, body_text hic this.1]

/-- What is left after the first word of a text is empty and the word is `w` exactly when the text, without the whitespace around it, is `w`. -/
theorem splitWord_eq_word {cs w : List Char} (hw : noSpace w) : splitWord cs = (w, []) ↔ trim cs = w := by
  constructor
  · intro h
    simp only [splitWord, Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have hs : strip ((trim cs).dropWhile (!isSpace ·)) = [] := by rw [← strip_trim, h₂]; rfl
    have hd : (trim cs).dropWhile (!isSpace ·) = [] := by
      cases hc : (trim cs).dropWhile (!isSpace ·) with
      | nil => rfl
      | cons c rest =>
        exfalso
        have hall : ∀ x ∈ c :: rest, isSpace x = true := by
          rw [hc] at hs
          simpa [strip, List.filter_eq_nil_iff] using hs
        have hlast : (trim cs).getLast? = (c :: rest).getLast? := by
          rw [← List.takeWhile_append_dropWhile (p := (!isSpace ·)) (l := trim cs), hc, List.getLast?_append]
          simp [List.getLast?_cons]
        obtain ⟨x, hx⟩ : ∃ x, (c :: rest).getLast? = some x := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
        have h' : isSpace x = true := hall x (List.mem_of_getLast? hx)
        rw [hx, trim, List.getLast?_reverse] at hlast
        have := List.head?_dropWhile_not isSpace (cs.dropWhile isSpace).reverse
        rw [hlast] at this
        simp [h'] at this
    rw [← List.takeWhile_append_dropWhile (p := (!isSpace ·)) (l := trim cs), h₁, hd, List.append_nil]
  · intro h
    have hall : ∀ {l : List Char}, noSpace l → l.takeWhile (!isSpace ·) = l ∧ l.dropWhile (!isSpace ·) = [] := by
      intro l hl
      induction l with
      | nil => exact ⟨rfl, rfl⟩
      | cons c l ih =>
        have := ih fun d hd => hl d (List.mem_cons_of_mem _ hd)
        simp [hl c (List.mem_cons_self ..), this.1, this.2]
    simp only [splitWord, h, (hall hw).1, (hall hw).2]
    rfl

/-- A text is read into `end` exactly when it starts with the marker and the text after the marker is `end` alone, but for the whitespace around it. -/
theorem read_eq_rangeEnd_iff {t : List Char} :
    read ic t = some (.ok .rangeEnd) ↔
      ((trim t).take marker.length).map Char.toLower = marker ∧ trim (body t) = "end".toList := by
  have hw : noSpace "end".toList := by unfold noSpace; simp (config := { decide := true }) [isSpace]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hm
      rw [read_eq_none_iff.mpr hm] at h
      cases h
    · have hb := readBody_of_read h
      obtain ⟨head, tail, hs⟩ : ∃ (head : List Char) (tail : Option (List Char)),
          (body t).splitOn ';' = head :: tail.toList := by
        unfold readBody at hb
        split at hb
        · exact ⟨_, none, by assumption⟩
        · exact ⟨_, some _, by assumption⟩
        · simp [bind, Option.bind] at hb
      rw [readBody_eq hs] at hb
      split at hb
      · split at hb <;> simp [Option.bind_eq_some_iff] at hb
      · split at hb
        · simp [Option.bind_eq_some_iff] at hb
        · split at hb
          · rename_i hkind
            split at hb
            · rename_i hnone
              rw [hnone.2] at hs
              rw [eq_of_splitOn_singleton hs]
              exact (splitWord_eq_word hw).mp (Prod.ext hkind hnone.1)
            · cases hb
          · cases hb
  · rintro ⟨hm, hb⟩
    have hsplit := (splitWord_eq_word hw).mpr hb
    have hsemi : ';' ∉ body t := by
      intro hmem
      have : ';' ∈ strip (body t) := by simp [strip, hmem, isSpace]
      rw [← strip_trim, hb] at this
      revert this
      decide
    have hs : (body t).splitOn ';' = body t :: (none : Option (List Char)).toList := List.splitOn_eq_singleton hsemi
    have hbody : readBody ic (body t) = some .rangeEnd := by
      rw [readBody_eq hs, hsplit]
      rfl
    simp [read, startsWithMarker, hm, hbody]

/-- A text that starts with the marker and is not read into a trace link is read into an error. -/
theorem read_eq_error {t : List Char} (hm : ((trim t).take marker.length).map Char.toLower = marker)
    (h : ∀ l, read ic t ≠ some (.ok l)) : read ic t = some (.error ()) := by
  have hs : startsWithMarker t = true := by simp [startsWithMarker, hm]
  unfold read at h ⊢
  simp only [hs, ↓reduceIte] at h ⊢
  split
  · rename_i l hl
    exact absurd (by rw [hl]) (h l)
  · rfl

end TraceCommentText

end

section
open TraceCommentText

formalizes TRACE_004.marker
  as ∀ (ic : IdentChars) (text : List Char),
    read ic text = none ↔ ((trim text).take marker.length).map Char.toLower ≠ marker
  with read_eq_none_iff
formalizes TRACE_004.not_a_link
  as ∀ (ic : IdentChars) (text : List Char),
    read ic text = none ↔ ((trim text).take marker.length).map Char.toLower ≠ marker
  with read_eq_none_iff
formalizes TRACE_004.references
  as ∀ (ic : IdentChars) (l : TraceComments.Link), ic.plain → valid ic l → read ic (text l) = some (.ok l)
  with read_text
formalizes TRACE_004.spec_declarations
  as ∀ (ic : IdentChars) (l : TraceComments.Link), ic.plain → valid ic l → read ic (text l) = some (.ok l)
  with read_text
formalizes TRACE_004.range_end
  as ∀ (ic : IdentChars) (t : List Char),
    read ic t = some (.ok .rangeEnd) ↔
      ((trim t).take marker.length).map Char.toLower = marker ∧ trim (body t) = "end".toList
  with read_eq_rangeEnd_iff
formalizes TRACE_004.read
  as ∀ (ic : IdentChars) (l : TraceComments.Link), ic.plain → valid ic l → read ic (text l) = some (.ok l)
  with read_text
formalizes TRACE_004.read
  as ∀ (ic : IdentChars) (t : List Char) (l : TraceComments.Link), ic.plain → read ic t = some (.ok l) →
    strip (body t) = strip (body (text l))
  with strip_body_of_read
formalizes TRACE_004.malformed
  as ∀ (ic : IdentChars) (t : List Char),
    ((trim t).take marker.length).map Char.toLower = marker →
      (∀ l, read ic t ≠ some (.ok l)) → read ic t = some (.error ())
  with read_eq_error
formalizes TRACE_004.malformed
  as ∀ (ic : IdentChars) (t : List Char) (l : TraceComments.Link), ic.plain → read ic t = some (.ok l) →
    strip (body t) = strip (body (text l))
  with strip_body_of_read
formalizes TRACE_004.malformed
  as ∀ (ic : IdentChars) (t : List Char) (l : TraceComments.Link), ic.plain → read ic t = some (.ok l) → valid ic l
  with valid_of_read

end
