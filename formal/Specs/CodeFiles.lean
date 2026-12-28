module

public import Kukw.TraceLink
public import Requirements.Proj
public import Specs.FormalBaseDir

/-!
# Spec: the files of the implementation and the tests

Which files of a project Kukw reads as its implementation and its tests, and
with which line comment, as Lean functions on the setting `code` of
`kukw.config.toml` and on paths. A path is the list of its components relative
to the root of the project, such as `["Kukw", "Cli.lean"]`, and a pattern is
read from its text into the list of its components, as `FormalBaseDir` reads
`formalDir`.

Reading the TOML of the file is at the boundary of the spec: an entry of `code` is the
text of its patterns and its line comment, and a `code` that is not an array of such
tables is an error (`PROJ_002.invalid_code`). The file system is at the boundary too:
the files of a project are the paths of its regular files, found without following
symbolic links (`PROJ_002.no_symlinks`), and a directory that cannot be searched is an
error (`PROJ_002.unsearchable_directory`). So is what Kukw prints: the errors
(`PROJ_002.invalid_code`, `PROJ_002.ambiguous_line_comment`,
`PROJ_002.unreadable_file`), the warnings (`PROJ_002.no_match_warned`), and that no
comments were read (`PROJ_002.not_set_reported`). The tests of the implementation check
the claim of each theorem with representative values.

The links at the end of the module state, for each theorem that formalizes an
acceptance criterion of `PROJ_002`, the proposition that it proves. The other
theorems, `readPattern_of_not_exclude`, `readPattern_exclude` and
`mapM_eq_none`, are lemmas of these proofs.
-/

public section

namespace CodeFiles

open FormalBaseDir (Dir PlainPath components allowed componentAllowed not_plainPath_iff)

/-! ## Matching a component -/

/-- A component of a pattern, such as `*.lean`. The components of a path, which it matches, are plain strings. -/
abbrev Pattern.Component := String

/-- Whether a component of a path is hidden: it starts with `.`, such as `.git`. -/
@[expose] def hidden (c : String) : Bool :=
  c.toList.head? == some '.'

/--
Whether the characters `cs` of a component match the characters `ps` of a
component of a pattern, where `*` matches any sequence of characters and every
other character matches itself.
-/
@[expose] def wild : List Char → List Char → Bool
  | [], cs => cs.isEmpty
  | '*' :: ps, cs =>
    wild ps cs || match cs with
      | [] => false
      | _ :: cs' => wild ('*' :: ps) cs'
  | _ :: _, [] => false
  | p :: ps, c :: cs => p == c && wild ps cs
termination_by ps cs => ps.length + cs.length

/--
Whether the component `c` of a path matches the component `p` of a pattern:
`*` matches any sequence of characters, and a hidden component is matched only
by a component of a pattern that is hidden too.
-/
@[expose] def componentMatches (p : Pattern.Component) (c : String) : Bool :=
  (!hidden c || hidden p) && wild p.toList c.toList

/-! ## Matching a path -/

/-- The component of a pattern that matches zero or more components. -/
@[expose] def doubleStar : Pattern.Component := "**"

/--
Whether the path `cs` matches the components `ps` of a pattern: `**` matches
zero or more components that are not hidden, and every other component of the
pattern matches one component of the path.
-/
@[expose] def pathMatches : List Pattern.Component → List String → Bool
  | [], cs => cs.isEmpty
  | p :: ps, cs =>
    if p = doubleStar then
      pathMatches ps cs || match cs with
        | [] => false
        | c :: cs' => !hidden c && pathMatches (p :: ps) cs'
    else match cs with
      | [] => false
      | c :: cs' => componentMatches p c && pathMatches ps cs'
termination_by ps cs => ps.length + cs.length

/-! ## Patterns and entries -/

/-- A pattern: whether it excludes files, written with `!`, and its components. -/
structure Pattern where
  /-- Whether the pattern starts with `!`, so that it excludes the files it matches. -/
  exclude : Bool
  /-- The components of the pattern after `!`, such as `["Kukw", "**", "*.lean"]`. -/
  components : List Pattern.Component
  deriving DecidableEq

/-- Whether the pattern `p` matches the path `path`. -/
@[expose] def Pattern.matches (p : Pattern) (path : List String) : Bool :=
  pathMatches p.components path

/--
The pattern written as `s`: a pattern that excludes files when `s` starts with
`!`, and whose components are those of the rest of `s`, or `none` when the rest
is not a path of one or more components, none of which is empty, `.` or `..`.
-/
@[expose] def readPattern (s : String) : Option Pattern :=
  match s.toList with
  | '!' :: cs =>
    let rest := String.ofList cs
    if allowed rest then some { exclude := true, components := components rest } else none
  | _ => if allowed s then some { exclude := false, components := components s } else none

/-- Whether `c` may be the line comment of an entry: it is not empty and has no whitespace. -/
@[expose] def lineCommentAllowed (c : String) : Bool :=
  !c.toList.isEmpty && c.toList.all (!·.isWhitespace)

/-- An entry of `code`: its patterns and the line comment of the files it selects. -/
structure Entry where
  /-- The patterns of `files`. -/
  patterns : List Pattern
  /-- The line comment of `lineComment`. -/
  lineComment : String

/--
The entry with the patterns written as `files` and the line comment
`lineComment`, or `none` when a pattern is not allowed, when every pattern
excludes files, or when the line comment is not allowed.
-/
@[expose] def readEntry (files : List String) (lineComment : String) : Option Entry :=
  match files.mapM readPattern with
  | some ps =>
    if ps.any (!·.exclude) && lineCommentAllowed lineComment then some { patterns := ps, lineComment }
    else none
  | none => none

/--
Whether the entry `e` selects the path `path`: a pattern of the entry without
`!` matches it, and no pattern of the entry with `!` matches it.
-/
@[expose] def Entry.selects (e : Entry) (path : List String) : Bool :=
  e.patterns.any (fun p => !p.exclude && p.matches path) && !e.patterns.any (fun p => p.exclude && p.matches path)

/-! ## The files that Kukw reads -/

/--
How Kukw reads the file at the path `path`, given the entries `entries` and the
directory of the formal base `formalDir`: `some (some c)` when it reads the file
with the line comment `c`, `some none` when it does not read the file, and
`none` when entries with different line comments select it, which is an error.
-/
@[expose] def lineCommentOf (entries : List Entry) (formalDir : Dir) (path : List String) : Option (Option String) :=
  if formalDir.1.isPrefixOf path then some none
  else match (entries.filter (·.selects path)).map (·.lineComment) with
    | [] => some none
    | c :: cs => if cs.all (· == c) then some (some c) else none

/--
The files that Kukw reads, each with its line comment, among the files `files`
of the project, given the entries `entries` and the directory of the formal
base `formalDir`, or `none` when entries with different line comments select a
file.
-/
@[expose] def codeFiles (entries : List Entry) (formalDir : Dir) :
    List (List String) → Option (List (List String × String))
  | [] => some []
  | f :: fs => do
    let rest ← codeFiles entries formalDir fs
    match ← lineCommentOf entries formalDir f with
    | some c => some ((f, c) :: rest)
    | none => some rest

/-! ## Theorems on components -/

/-- A pattern component without characters matches exactly the empty sequence. -/
theorem wild_nil (cs : List Char) : wild [] cs = true ↔ cs = [] := by
  simp [wild]

/-- `*` followed by `ps` matches a sequence exactly when a suffix of it matches `ps`. -/
theorem wild_star (ps cs : List Char) :
    wild ('*' :: ps) cs = true ↔ ∃ pre suf, cs = pre ++ suf ∧ wild ps suf = true := by
  induction cs with
  | nil =>
    simp only [wild, Bool.or_false]
    constructor
    · intro h
      exact ⟨[], [], rfl, h⟩
    · rintro ⟨pre, suf, h, hm⟩
      rw [(List.append_eq_nil_iff.mp h.symm).2] at hm
      exact hm
  | cons c cs ih =>
    rw [wild]
    simp only [Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨pre, suf, rfl, h⟩)
      · exact ⟨[], c :: cs, rfl, h⟩
      · exact ⟨c :: pre, suf, rfl, h⟩
    · rintro ⟨pre, suf, h, hm⟩
      cases pre with
      | nil => simp at h; subst h; exact .inl hm
      | cons x pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨pre, suf, rfl, hm⟩

/-- A character other than `*` matches itself only, followed by a sequence that matches the rest. -/
theorem wild_char {p : Char} (hp : p ≠ '*') (ps cs : List Char) :
    wild (p :: ps) cs = true ↔ ∃ suf, cs = p :: suf ∧ wild ps suf = true := by
  cases cs with
  | nil => simp [wild]
  | cons c cs =>
    simp only [wild, Bool.and_eq_true, beq_iff_eq, List.cons.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨cs, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨suf, ⟨rfl, rfl⟩, h⟩
      exact ⟨rfl, h⟩

/-- `*` alone matches any sequence of characters. -/
theorem wild_star_nil (cs : List Char) : wild ['*'] cs = true :=
  (wild_star [] cs).mpr ⟨cs, [], by simp, by simp [wild]⟩

/-- A component of a path matches a component of a pattern exactly when it is hidden only if the pattern component is, and its characters match. -/
theorem componentMatches_iff (p : Pattern.Component) (c : String) :
    componentMatches p c = true ↔ (hidden c = true → hidden p = true) ∧ wild p.toList c.toList = true := by
  simp only [componentMatches, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h | h, hw⟩
    · exact ⟨fun hc => by simp [hc] at h, hw⟩
    · exact ⟨fun _ => h, hw⟩
  · rintro ⟨h, hw⟩
    refine ⟨?_, hw⟩
    cases hc : hidden c
    · exact .inl rfl
    · exact .inr (h hc)

/-- A hidden component of a path is matched only by a hidden component of a pattern. -/
theorem hidden_of_componentMatches {p : Pattern.Component} {c : String} (h : componentMatches p c = true) (hc : hidden c = true) :
    hidden p = true :=
  ((componentMatches_iff p c).mp h).1 hc

/-! ## Theorems on paths -/

/-- A pattern without components matches exactly the empty path. -/
theorem pathMatches_nil (cs : List String) : pathMatches [] cs = true ↔ cs = [] := by
  simp [pathMatches]

/--
`**` followed by `ps` matches a path exactly when the path is components that
are not hidden followed by a path that matches `ps`.
-/
theorem pathMatches_doubleStar (ps : List Pattern.Component) (cs : List String) :
    pathMatches (doubleStar :: ps) cs = true ↔
      ∃ pre suf, cs = pre ++ suf ∧ (∀ c ∈ pre, hidden c = false) ∧ pathMatches ps suf = true := by
  induction cs with
  | nil =>
    rw [pathMatches]
    simp only [↓reduceIte, Bool.or_false]
    constructor
    · intro h
      exact ⟨[], [], rfl, by simp, h⟩
    · rintro ⟨pre, suf, h, -, hm⟩
      rw [(List.append_eq_nil_iff.mp h.symm).2] at hm
      exact hm
  | cons c cs ih =>
    rw [pathMatches]
    simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro (h | ⟨hc, pre, suf, rfl, hpre, h⟩)
      · exact ⟨[], c :: cs, rfl, by simp, h⟩
      · refine ⟨c :: pre, suf, rfl, ?_, h⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hc
        · exact hpre x hx
    · rintro ⟨pre, suf, h, hpre, hm⟩
      cases pre with
      | nil => simp at h; subst h; exact .inl hm
      | cons x pre =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨hpre _ (List.mem_cons_self ..), pre, suf, rfl,
          fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm⟩

/-- A component of a pattern other than `**` matches one component of the path, followed by a path that matches the rest. -/
theorem pathMatches_cons {p : Pattern.Component} (hp : p ≠ doubleStar) (ps : List Pattern.Component) (cs : List String) :
    pathMatches (p :: ps) cs = true ↔
      ∃ c suf, cs = c :: suf ∧ componentMatches p c = true ∧ pathMatches ps suf = true := by
  cases cs with
  | nil => rw [pathMatches]; simp [hp]
  | cons c cs =>
    rw [pathMatches]
    simp only [hp, ↓reduceIte, Bool.and_eq_true, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, cs, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

/-! ## Theorems on patterns and entries -/

/-- A pattern without `!` is read into its components, when they are allowed. -/
theorem readPattern_of_not_exclude {s : String} (h : s.toList.head? ≠ some '!') :
    readPattern s = if allowed s then some { exclude := false, components := components s } else none := by
  unfold readPattern
  split
  · rename_i cs hs
    simp [hs] at h
  · rfl

/-- A pattern with `!` excludes files, and is read into the components of the rest, when they are allowed. -/
theorem readPattern_exclude (s : String) :
    readPattern ("!" ++ s) = if allowed s then some { exclude := true, components := components s } else none := by
  simp [readPattern, String.toList_append]

/-- A text that does not start with `!` and is a plain path is read as a pattern that includes files. -/
theorem readPattern_of_allowed {p : PlainPath} (h : p.1.toList.head? ≠ some '!') :
    readPattern p.1 = some { exclude := false, components := components p.1 } := by
  rw [readPattern_of_not_exclude h]
  simp [p.2]

/-- A text that does not start with `!` and is no plain path is not a pattern. -/
theorem readPattern_of_not_allowed {s : String} (h : s.toList.head? ≠ some '!') (hp : ¬ ∃ p : PlainPath, p.1 = s) :
    readPattern s = none := by
  rw [readPattern_of_not_exclude h]
  simp [not_plainPath_iff.mp hp]

/-- `!` followed by a plain path is read as a pattern that excludes files. -/
theorem readPattern_exclude_of_allowed (p : PlainPath) :
    readPattern ("!" ++ p.1) = some { exclude := true, components := components p.1 } := by
  rw [readPattern_exclude]
  simp [p.2]

/-- `!` followed by a text that is no plain path is not a pattern. -/
theorem readPattern_exclude_of_not_allowed {s : String} (hp : ¬ ∃ p : PlainPath, p.1 = s) :
    readPattern ("!" ++ s) = none := by
  rw [readPattern_exclude]
  simp [not_plainPath_iff.mp hp]

/-- A pattern that is read has one or more components, none of which is empty, `.` or `..`. -/
theorem components_of_readPattern {s : String} {p : Pattern} (h : readPattern s = some p) :
    p.components ≠ [] ∧ ∀ c ∈ p.components, componentAllowed c = true := by
  unfold readPattern at h
  split at h <;>
  · try dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      refine ⟨FormalBaseDir.components_ne_nil _, ?_⟩
      simpa [allowed] using ‹allowed _ = true›
    · cases h

/-- An entry that is read has a pattern without `!`, and a line comment that is not empty and has no whitespace. -/
theorem readEntry_some {files : List String} {lineComment : String} {e : Entry}
    (h : readEntry files lineComment = some e) :
    (∃ p ∈ e.patterns, p.exclude = false) ∧ lineCommentAllowed lineComment = true ∧ e.lineComment = lineComment := by
  unfold readEntry at h
  split at h
  · split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hc
      exact ⟨hc.1, hc.2, rfl⟩
    · cases h
  · cases h

/-- `mapM` fails when it fails on an element. -/
theorem mapM_eq_none {α β : Type} {f : α → Option β} {xs : List α} {x : α} (hx : x ∈ xs) (h : f x = none) :
    xs.mapM f = none := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mapM_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · cases f y <;> simp [ih hx]

/-- An entry with a pattern that is not allowed is an error. -/
theorem readEntry_of_readPattern_none {files : List String} {s : String} (hs : s ∈ files)
    (h : readPattern s = none) (lineComment : String) : readEntry files lineComment = none := by
  simp [readEntry, mapM_eq_none hs h]

/-- An entry whose patterns all exclude files is an error. -/
theorem readEntry_of_all_exclude {files : List String} {ps : List Pattern} (hps : files.mapM readPattern = some ps)
    (h : ∀ p ∈ ps, p.exclude = true) (lineComment : String) : readEntry files lineComment = none := by
  simp only [readEntry, hps]
  have : ps.any (!·.exclude) = false := by simpa using h
  simp [this]

/-- An entry whose line comment is not allowed is an error. -/
theorem readEntry_of_lineComment {lineComment : String} (h : lineCommentAllowed lineComment = false)
    (files : List String) : readEntry files lineComment = none := by
  unfold readEntry
  split
  · simp [h]
  · rfl

/-- Allowed patterns, one of them without `!`, and an allowed line comment, are read into an entry. -/
theorem readEntry_of_allowed {files : List String} {ps : List Pattern} {lineComment : String}
    (hps : files.mapM readPattern = some ps) (hx : ∃ p ∈ ps, p.exclude = false)
    (hc : lineCommentAllowed lineComment = true) :
    readEntry files lineComment = some { patterns := ps, lineComment } := by
  have : ps.any (!·.exclude) = true := by simpa using hx
  simp [readEntry, hps, this, hc]

/-- An entry selects a path exactly when a pattern without `!` matches it and no pattern with `!` matches it. -/
theorem selects_iff (e : Entry) (path : List String) :
    e.selects path = true ↔
      (∃ p ∈ e.patterns, p.exclude = false ∧ p.matches path = true) ∧
        ∀ p ∈ e.patterns, p.exclude = true → p.matches path = false := by
  simp [Entry.selects]

/-- The order of the patterns of an entry does not matter. -/
theorem selects_perm {e : Entry} {ps : List Pattern} (h : e.patterns.Perm ps) (path : List String) :
    ({ patterns := ps, lineComment := e.lineComment } : Entry).selects path = e.selects path := by
  simp only [Entry.selects]
  rw [h.any_eq, h.any_eq]

/-! ## Theorems on the files that Kukw reads -/

/-- Without entries, such as when `code` is missing, Kukw reads no files. -/
theorem codeFiles_nil (formalDir : Dir) (files : List (List String)) :
    codeFiles [] formalDir files = some [] := by
  induction files with
  | nil => rfl
  | cons f fs ih => simp [codeFiles, ih, lineCommentOf]

/-- How a file is read, when it is not an error: with the line comment of every entry that selects it, unless it is in the directory of the formal base. -/
theorem lineCommentOf_some {entries : List Entry} {formalDir : Dir} {path : List String} {r : Option String}
    (h : lineCommentOf entries formalDir path = some r) (c : String) :
    r = some c ↔ formalDir.1.isPrefixOf path = false ∧ ∃ e ∈ entries, e.selects path = true ∧ e.lineComment = c := by
  unfold lineCommentOf at h
  split at h
  · rename_i hf
    simp only [Option.some.injEq] at h
    subst h
    simp [hf]
  · rename_i hf
    simp only [Bool.not_eq_true] at hf
    split at h
    · rename_i hl
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hl
      simp only [reduceCtorEq, hf, true_and, false_iff, not_exists, not_and]
      intro e he hs
      simp [hl e he] at hs
    · rename_i c' cs hl
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        subst h
        simp only [Option.some.injEq, hf, true_and]
        have hmem : ∀ x, x ∈ (entries.filter (·.selects path)).map (·.lineComment) ↔ x = c' := by
          intro x
          rw [hl]
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hx)
            · rfl
            · simpa using List.all_eq_true.mp hall x hx
          · exact .inl
        constructor
        · rintro rfl
          have := (hmem c').mpr rfl
          simp only [List.mem_map, List.mem_filter] at this
          obtain ⟨e, ⟨he, hs⟩, hc⟩ := this
          exact ⟨e, he, hs, hc⟩
        · rintro ⟨e, he, hs, rfl⟩
          exact ((hmem e.lineComment).mp (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hs⟩, rfl⟩)).symm
      · cases h

/-- Reading a file is an error exactly when it is outside the directory of the formal base and entries with different line comments select it. -/
theorem lineCommentOf_none {entries : List Entry} {formalDir : Dir} {path : List String} :
    lineCommentOf entries formalDir path = none ↔
      formalDir.1.isPrefixOf path = false ∧
        ∃ e₁ ∈ entries, ∃ e₂ ∈ entries, e₁.selects path = true ∧ e₂.selects path = true ∧
          e₁.lineComment ≠ e₂.lineComment := by
  unfold lineCommentOf
  split
  · rename_i hf
    simp [hf]
  · rename_i hf
    simp only [Bool.not_eq_true] at hf
    rw [and_iff_right hf]
    split
    · rename_i hl
      simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at hl
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro e₁ h₁ _ _ s₁
      simp [hl e₁ h₁] at s₁
    · rename_i c cs hl
      have hmem : ∀ e ∈ entries, e.selects path = true → e.lineComment ∈ c :: cs := by
        intro e he hs
        rw [← hl]
        exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, hs⟩, rfl⟩
      have hc : c ∈ (entries.filter (·.selects path)).map (·.lineComment) := by rw [hl]; simp
      simp only [List.mem_map, List.mem_filter] at hc
      obtain ⟨e₀, ⟨he₀, hs₀⟩, rfl⟩ := hc
      split
      · rename_i hall
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro e₁ h₁ e₂ h₂ s₁ s₂
        have eq : ∀ e ∈ entries, e.selects path = true → e.lineComment = e₀.lineComment := by
          intro e he hs
          have := hmem e he hs
          simp only [List.mem_cons] at this
          rcases this with h | h
          · exact h
          · simpa using List.all_eq_true.mp hall _ h
        rw [eq e₁ h₁ s₁, eq e₂ h₂ s₂]
        exact fun h => h rfl
      · rename_i hall
        simp only [true_iff]
        have : ∃ x ∈ cs, x ≠ e₀.lineComment := by
          apply Classical.byContradiction
          intro hn
          apply hall
          apply List.all_eq_true.mpr
          intro x hx
          by_cases hxc : x = e₀.lineComment
          · simp [hxc]
          · exact absurd ⟨x, hx, hxc⟩ hn
        obtain ⟨x, hx, hne⟩ := this
        have hx' : x ∈ (entries.filter (·.selects path)).map (·.lineComment) := by rw [hl]; simp [hx]
        simp only [List.mem_map, List.mem_filter] at hx'
        obtain ⟨e₁, ⟨he₁, hs₁⟩, rfl⟩ := hx'
        exact ⟨e₁, he₁, e₀, he₀, hs₁, hs₀, hne⟩

/--
The files that Kukw reads, when it is not an error, are exactly the files of
the project outside the directory of the formal base that an entry selects,
each with the line comment of the entries that select it.
-/
theorem mem_codeFiles {entries : List Entry} {formalDir : Dir} {files : List (List String)}
    {r : List (List String × String)} (h : codeFiles entries formalDir files = some r)
    (path : List String) (c : String) :
    (path, c) ∈ r ↔ path ∈ files ∧ formalDir.1.isPrefixOf path = false ∧
      ∃ e ∈ entries, e.selects path = true ∧ e.lineComment = c := by
  induction files generalizing r with
  | nil =>
    simp only [codeFiles, Option.some.injEq] at h
    subst h
    simp
  | cons f fs ih =>
    simp only [codeFiles, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨rest, hrest, h⟩ := h
    obtain ⟨o, ho, h⟩ := h
    have ih := ih hrest
    have hf := lineCommentOf_some ho
    cases o with
    | none =>
      simp only [Option.some.injEq] at h
      subst h
      rw [ih, List.mem_cons]
      constructor
      · rintro ⟨hm, hrest⟩
        exact ⟨.inr hm, hrest⟩
      · rintro ⟨rfl | hm, hrest⟩
        · exact absurd ((hf c).mpr hrest) (by simp)
        · exact ⟨hm, hrest⟩
    | some c' =>
      simp only [Option.some.injEq] at h
      subst h
      rw [List.mem_cons, ih, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hm, hrest⟩)
        · exact ⟨.inl rfl, (hf _).mp rfl⟩
        · exact ⟨.inr hm, hrest⟩
      · rintro ⟨rfl | hm, hrest⟩
        · exact .inl ⟨rfl, (Option.some.inj ((hf c).mpr hrest)).symm⟩
        · exact .inr ⟨hm, hrest⟩

/-- Reading the files is an error exactly when entries with different line comments select a file of the project outside the directory of the formal base. -/
theorem codeFiles_eq_none {entries : List Entry} {formalDir : Dir} {files : List (List String)} :
    codeFiles entries formalDir files = none ↔
      ∃ path ∈ files, lineCommentOf entries formalDir path = none := by
  induction files with
  | nil => simp [codeFiles]
  | cons f fs ih =>
    simp only [codeFiles, Option.bind_eq_bind, List.mem_cons, exists_eq_or_imp]
    cases hrest : codeFiles entries formalDir fs with
    | none => simp [ih.mp hrest]
    | some rest =>
      have : ¬ ∃ path ∈ fs, lineCommentOf entries formalDir path = none := fun h => by
        simp [ih.mpr h] at hrest
      simp only [Option.bind_some, this, or_false]
      cases lineCommentOf entries formalDir f with
      | none => simp
      | some o => cases o <;> simp

end CodeFiles

end

section
open CodeFiles FormalBaseDir

formalizes code_entry with Entry
formalizes code_pattern with Pattern
formalizes code_pattern_component with Pattern.Component

formalizes PROJ_002.rejects_other_code
  as ∀ (files : List String) (lineComment : String) (e : Entry), readEntry files lineComment = some e →
    (∃ p ∈ e.patterns, p.exclude = false) ∧ lineCommentAllowed lineComment = true ∧ e.lineComment = lineComment
  with readEntry_some
formalizes PROJ_002.rejects_other_code
  as ∀ (files : List String) (s : String), s ∈ files → readPattern s = none →
    ∀ lineComment : String, readEntry files lineComment = none
  with readEntry_of_readPattern_none
formalizes PROJ_002.rejects_other_code
  as ∀ (files : List String) (ps : List Pattern), files.mapM readPattern = some ps →
    (∀ p ∈ ps, p.exclude = true) → ∀ lineComment : String, readEntry files lineComment = none
  with readEntry_of_all_exclude
formalizes PROJ_002.rejects_other_code
  as ∀ lineComment : String, lineCommentAllowed lineComment = false →
    ∀ files : List String, readEntry files lineComment = none
  with readEntry_of_lineComment
formalizes PROJ_002.accepts_code
  as ∀ (files : List String) (ps : List Pattern) (lineComment : String), files.mapM readPattern = some ps →
    (∃ p ∈ ps, p.exclude = false) → lineCommentAllowed lineComment = true →
    readEntry files lineComment = some { patterns := ps, lineComment }
  with readEntry_of_allowed

formalizes PROJ_002.accepts_pattern
  as ∀ p : PlainPath, p.1.toList.head? ≠ some '!' →
    readPattern p.1 = some { exclude := false, components := components p.1 }
  with readPattern_of_allowed
formalizes PROJ_002.accepts_pattern
  as ∀ p : PlainPath, readPattern ("!" ++ p.1) = some { exclude := true, components := components p.1 }
  with readPattern_exclude_of_allowed
formalizes PROJ_002.rejects_other_pattern
  as ∀ s : String, s.toList.head? ≠ some '!' → (¬ ∃ p : PlainPath, p.1 = s) → readPattern s = none
  with readPattern_of_not_allowed
formalizes PROJ_002.rejects_other_pattern
  as ∀ s : String, (¬ ∃ p : PlainPath, p.1 = s) → readPattern ("!" ++ s) = none
  with readPattern_exclude_of_not_allowed
formalizes PROJ_002.rejects_other_pattern
  as ∀ (s : String) (p : Pattern), readPattern s = some p →
    p.components ≠ [] ∧ ∀ c ∈ p.components, componentAllowed c = true
  with components_of_readPattern
formalizes PROJ_002.matching as ∀ cs : List Char, wild [] cs = true ↔ cs = [] with wild_nil
formalizes PROJ_002.matching
  as ∀ ps cs : List Char, wild ('*' :: ps) cs = true ↔ ∃ pre suf, cs = pre ++ suf ∧ wild ps suf = true
  with wild_star
formalizes PROJ_002.matching
  as ∀ p : Char, p ≠ '*' → ∀ ps cs : List Char,
    wild (p :: ps) cs = true ↔ ∃ suf, cs = p :: suf ∧ wild ps suf = true
  with wild_char
formalizes PROJ_002.matching as ∀ cs : List Char, wild ['*'] cs = true with wild_star_nil
formalizes PROJ_002.matching as ∀ cs : List String, pathMatches [] cs = true ↔ cs = [] with pathMatches_nil
formalizes PROJ_002.matching
  as ∀ (ps : List Pattern.Component) (cs : List String), pathMatches (doubleStar :: ps) cs = true ↔
    ∃ pre suf, cs = pre ++ suf ∧ (∀ c ∈ pre, hidden c = false) ∧ pathMatches ps suf = true
  with pathMatches_doubleStar
formalizes PROJ_002.matching
  as ∀ p : Pattern.Component, p ≠ doubleStar → ∀ (ps : List Pattern.Component) (cs : List String), pathMatches (p :: ps) cs = true ↔
    ∃ c suf, cs = c :: suf ∧ componentMatches p c = true ∧ pathMatches ps suf = true
  with pathMatches_cons

formalizes PROJ_002.hidden
  as ∀ (p : Pattern.Component) (c : String),
    componentMatches p c = true ↔ (hidden c = true → hidden p = true) ∧ wild p.toList c.toList = true
  with componentMatches_iff
formalizes PROJ_002.hidden
  as ∀ (p : Pattern.Component) (c : String), componentMatches p c = true → hidden c = true → hidden p = true
  with hidden_of_componentMatches
formalizes PROJ_002.hidden
  as ∀ (ps : List Pattern.Component) (cs : List String), pathMatches (doubleStar :: ps) cs = true ↔
    ∃ pre suf, cs = pre ++ suf ∧ (∀ c ∈ pre, hidden c = false) ∧ pathMatches ps suf = true
  with pathMatches_doubleStar

formalizes PROJ_002.selects
  as ∀ (e : Entry) (path : List String), e.selects path = true ↔
    (∃ p ∈ e.patterns, p.exclude = false ∧ p.matches path = true) ∧
      ∀ p ∈ e.patterns, p.exclude = true → p.matches path = false
  with selects_iff
formalizes PROJ_002.selects
  as ∀ (e : Entry) (ps : List Pattern), e.patterns.Perm ps → ∀ path : List String,
    ({ patterns := ps, lineComment := e.lineComment } : Entry).selects path = e.selects path
  with selects_perm

formalizes PROJ_002.matched_files
  as ∀ (entries : List Entry) (formalDir : Dir) (files : List (List String))
    (r : List (List String × String)), codeFiles entries formalDir files = some r →
    ∀ (path : List String) (c : String), (path, c) ∈ r ↔ path ∈ files ∧ formalDir.1.isPrefixOf path = false ∧
      ∃ e ∈ entries, e.selects path = true ∧ e.lineComment = c
  with mem_codeFiles
formalizes PROJ_002.matched_files
  as ∀ (entries : List Entry) (formalDir : Dir) (path : List String) (r : Option String),
    lineCommentOf entries formalDir path = some r → ∀ c : String,
    (r = some c ↔ formalDir.1.isPrefixOf path = false ∧ ∃ e ∈ entries, e.selects path = true ∧ e.lineComment = c)
  with lineCommentOf_some

formalizes PROJ_002.one_line_comment
  as ∀ (entries : List Entry) (formalDir : Dir) (path : List String),
    lineCommentOf entries formalDir path = none ↔
      formalDir.1.isPrefixOf path = false ∧
        ∃ e₁ ∈ entries, ∃ e₂ ∈ entries, e₁.selects path = true ∧ e₂.selects path = true ∧
          e₁.lineComment ≠ e₂.lineComment
  with lineCommentOf_none
formalizes PROJ_002.one_line_comment
  as ∀ (entries : List Entry) (formalDir : Dir) (files : List (List String)),
    codeFiles entries formalDir files = none ↔ ∃ path ∈ files, lineCommentOf entries formalDir path = none
  with codeFiles_eq_none

formalizes PROJ_002.not_set
  as ∀ (formalDir : Dir) (files : List (List String)), codeFiles [] formalDir files = some []
  with codeFiles_nil

end
