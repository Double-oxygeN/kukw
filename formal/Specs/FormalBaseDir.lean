module

public import Kukw.TraceLink
public import Requirements.Proj

/-!
# Spec: the directory of the formal base

Where Kukw finds the formal base of a project, as Lean functions on the settings
of `kukw.config.toml`, on paths and on the symbolic links of a file system. A
path is the list of its components, and a directory is the list of the names of
the directories from the root of the file system down to it. Resolving a path
(`resolve`) gives `.` and `..` their meaning on its components, and follows
symbolic links, as the file system does.

Reading the file and its TOML is at the boundary of the spec: the settings are
the keys of the file with their values, and a project without the file has
none. So is the file system. Kukw does not resolve the directory of the formal
base itself: it asks the file system, without following symbolic links, whether
each directory on the way to it from the root of the project is a symbolic link
(`readDir`), and then passes the components of the directory, joined into a
relative path, to the operating system, with the root of the project as the
working directory.

Assumptions, which Kukw cannot detect when they are broken:

- The file system has the symbolic links `links`: it says that a directory is a
  symbolic link exactly when `links` gives it a target. It resolves a relative
  path in the working directory as `resolve` does: component by component, from
  the working directory, which it has already resolved, and following symbolic
  links. `inside_root` rests on it.
- The project does not change while a command runs, so the symbolic links that
  Kukw finds are those that the file system follows when the formal base is
  read.

The files and directories inside the directory of the formal base are read by
Lake, which Kukw does not control, and the spec says nothing about them.

## Acceptance criteria

The links at the end of the module state, for each theorem that formalizes an
acceptance criterion of `PROJ_001`, the proposition that it proves. The other
theorems, `splitSlash_ne_nil`, `resolve_of_firstLink`,
`componentAllowed_of_formalDir`, `ne_nil_of_formalDir`, `formalDir_of_readDir`
and `allowed_iff`, are lemmas of these proofs. The tests of the
implementation check the claim of each linked theorem with representative
values; the lemmas are checked only through the theorems whose proofs use them.
-/

public section

namespace FormalBaseDir

/-- A value of a setting: a string, or another TOML value, which the spec does not tell apart. -/
inductive Value where
  /-- A string. -/
  | string (s : String)
  /-- A value of another type, such as an integer or a table. -/
  | other

/-- The settings of `kukw.config.toml`: its keys with their values. A project without the file has no settings. -/
abbrev Settings := List (String × Value)

/-- The key of the setting that names the directory of the formal base. -/
@[expose] def key : String := "formalDir"

/-! ## Paths -/

/-- Splits characters at each `/`, into one or more groups. -/
@[expose] def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '/' then [] :: splitSlash cs
    else match splitSlash cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- The components of a path: its text split at each `/`, such as `["spec", "formal"]` for `spec/formal`. -/
@[expose] def components (p : String) : List String :=
  (splitSlash p.toList).map String.ofList

/-- Whether a component may stand in `formalDir`: it is not empty, `.` or `..`. -/
@[expose] def componentAllowed (c : String) : Bool :=
  c != "" && c != "." && c != ".."

/-- Whether every component of the path `p` is allowed, so that `formalDir` may be `p`. -/
@[expose] def allowed (p : String) : Bool :=
  (components p).all componentAllowed

/-- A plain path: one whose components are all allowed. -/
abbrev PlainPath := { p : String // allowed p }

/-! ## The file system -/

/--
The symbolic links of a file system: `links d` is the target of the directory
`d` when it is a symbolic link, as the components of a path, relative to the
directory that holds the link, or absolute when its first component is empty, as
`components` reads `/a/b`.
-/
abbrev Links := List String → Option (List String)

/--
Resolves the components `cs` of a relative path in the directory `d` of a file
system with the symbolic links `links`: the empty component and `.` stay in the
directory, `..` goes up, a name that is not a symbolic link goes down, and a
symbolic link is replaced by its target, which is resolved in the directory that
holds the link, or in the root of the file system when it is absolute. It
follows at most `n` symbolic links, and gives `none` when it meets more, as the
file system gives up on a loop of symbolic links.
-/
@[expose] def resolve (links : Links) : Nat → List String → List String → Option (List String)
  | _, d, [] => some d
  | n, d, c :: cs =>
    if c = "" ∨ c = "." then resolve links n d cs
    else if c = ".." then resolve links n d.dropLast cs
    else match links (d ++ [c]) with
      | none => resolve links n (d ++ [c]) cs
      | some t => match _hn : n with
        | 0 => none
        | m + 1 => resolve links m (if t.head? = some "" then [] else d) (t ++ cs)
termination_by n _ cs => (n, cs.length)

/--
The first directory on the way from the directory `d` down through the
components `cs` that `isLink` says is a symbolic link, or `none` when there is
none. Kukw looks for one on the way from the root of the project to the
directory of the formal base, with each directory relative to the root.
-/
@[expose] def firstLink (isLink : List String → Bool) (d : List String) : List String → Option (List String)
  | [] => none
  | c :: cs => if isLink (d ++ [c]) then some (d ++ [c]) else firstLink isLink (d ++ [c]) cs

/-! ## The directory of the formal base -/

/--
The directory of the formal base, as the components of a path relative to the
root of the project, given the settings `s`: the path that `formalDir` names,
or `formal` when it is missing. `none` when `formalDir` is not a string or not
an allowed path, which is an error.
-/
@[expose] def formalDir (s : Settings) : Option (List String) :=
  match s.lookup key with
  | none => some ["formal"]
  | some (.string p) => if allowed p then some (components p) else none
  | some .other => none

/-- A directory of the formal base, relative to the root of the project: one that some settings give, as its components. -/
abbrev Dir := { d : List String // ∃ s, formalDir s = some d }

/--
The directory of the formal base that Kukw reads, given the settings `s` and
`isLink`, which says whether a directory, relative to the root of the project,
is a symbolic link: the directory that `formalDir` gives, unless it or a
directory on the way to it from the root is a symbolic link, which is an error.
-/
@[expose] def readDir (s : Settings) (isLink : List String → Bool) : Option (List String) :=
  match formalDir s with
  | none => none
  | some cs => if (firstLink isLink [] cs).isSome then none else some cs

/-! ## Theorems on paths -/

/-- Splitting gives at least one group. -/
theorem splitSlash_ne_nil (cs : List Char) : splitSlash cs ≠ [] := by
  cases cs with
  | nil => simp [splitSlash]
  | cons c cs =>
    simp only [splitSlash]
    split
    · simp
    · split <;> simp

/-- A path has at least one component. -/
theorem components_ne_nil (p : String) : components p ≠ [] := by
  simp [components, splitSlash_ne_nil]

/-- `formalDir` is allowed exactly when no component of it is empty, `.` or `..`. -/
theorem allowed_iff (p : String) :
    allowed p = true ↔ ∀ c ∈ components p, c ≠ "" ∧ c ≠ "." ∧ c ≠ ".." := by
  simp [allowed, componentAllowed, and_assoc]

/-- A path whose components are none of empty, `.` and `..` is allowed. -/
theorem allowed_of_components {p : String} (h : ∀ c ∈ components p, c ≠ "" ∧ c ≠ "." ∧ c ≠ "..") :
    allowed p = true :=
  (allowed_iff p).mpr h

/-- An allowed path has no component that is empty, `.` or `..`: any other path is not allowed. -/
theorem components_of_allowed {p : String} (h : allowed p = true) :
    ∀ c ∈ components p, c ≠ "" ∧ c ≠ "." ∧ c ≠ ".." :=
  (allowed_iff p).mp h

/-- An absolute path, which starts with `/`, is not allowed: its first component is empty. -/
theorem allowed_slash_append (p : String) : allowed ("/" ++ p) = false := by
  simp [allowed, components, splitSlash, componentAllowed]

/-- The empty path is not allowed. -/
theorem allowed_empty : allowed "" = false := by
  simp [allowed, components, splitSlash, componentAllowed]

/--
Resolving allowed components, none of which leads to a symbolic link on the way
down from the directory `root ++ d`, goes down through each of them in turn.
-/
theorem resolve_of_firstLink {links : Links} {root d cs : List String}
    (h : ∀ c ∈ cs, componentAllowed c = true)
    (hl : firstLink (fun p => (links (root ++ p)).isSome) d cs = none) (n : Nat) :
    resolve links n (root ++ d) cs = some (root ++ d ++ cs) := by
  induction cs generalizing d with
  | nil => rw [resolve]; simp
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    simp only [componentAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨hempty, hdot⟩, hdotdot⟩ := hc
    simp only [firstLink] at hl
    split at hl
    · cases hl
    · rename_i hlink
      have hnone : links (root ++ d ++ [c]) = none := by
        simpa [List.append_assoc] using hlink
      have := ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) hl
      rw [resolve]
      simp only [hempty, hdot, hdotdot, or_self, ite_false, List.append_assoc] at hnone ⊢
      simp only [hnone]
      simpa [List.append_assoc] using this

/-! ## Theorems on symbolic links -/

/-- `firstLink` finds no symbolic link exactly when no directory on the way down through `cs` is one. -/
theorem firstLink_eq_none_iff {isLink : List String → Bool} {d cs : List String} :
    firstLink isLink d cs = none ↔ ∀ k < cs.length, isLink (d ++ cs.take (k + 1)) = false := by
  induction cs generalizing d with
  | nil => simp [firstLink]
  | cons c cs ih =>
    simp only [firstLink]
    split
    · rename_i hl
      refine iff_of_false (by simp) ?_
      intro hall
      have := hall 0 (by simp)
      simp [hl] at this
    · rename_i hl
      rw [ih]
      constructor
      · intro hall k hk
        cases k with
        | zero => simpa using hl
        | succ j =>
          have := hall j (by simp at hk; omega)
          simpa [List.append_assoc] using this
      · intro hall k hk
        have := hall (k + 1) (by simp; omega)
        simpa [List.append_assoc] using this

/-- What `firstLink` finds is a symbolic link on the way down through `cs`, and no directory above it on the way is one. -/
theorem firstLink_eq_some {isLink : List String → Bool} {d cs p : List String}
    (h : firstLink isLink d cs = some p) :
    ∃ k < cs.length, p = d ++ cs.take (k + 1) ∧ isLink p = true ∧
      ∀ j < k, isLink (d ++ cs.take (j + 1)) = false := by
  induction cs generalizing d with
  | nil => simp [firstLink] at h
  | cons c cs ih =>
    simp only [firstLink] at h
    split at h
    · rename_i hl
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨0, by simp, by simp, hl, by simp⟩
    · rename_i hl
      obtain ⟨k, hk, hp, hlink, hbefore⟩ := ih h
      refine ⟨k + 1, by simp; omega, by simp [hp, List.append_assoc], hlink, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hl
      | succ j =>
        have := hbefore j (by omega)
        simpa [List.append_assoc] using this

/-! ## Theorems on the directory of the formal base -/

/-- Without `kukw.config.toml`, the directory of the formal base is `formal`. -/
theorem formalDir_nil : formalDir [] = some ["formal"] := rfl

/-- Without the setting `formalDir`, the directory of the formal base is `formal`. -/
theorem formalDir_of_lookup_none {s : Settings} (h : s.lookup key = none) :
    formalDir s = some ["formal"] := by
  simp [formalDir, h]

/-- With an allowed path in `formalDir`, the directory of the formal base is that path. -/
theorem formalDir_of_allowed {s : Settings} {p : String} (h : s.lookup key = some (.string p))
    (hp : allowed p = true) : formalDir s = some (components p) := by
  simp [formalDir, h, hp]

/-- A path in `formalDir` that is not allowed is an error. -/
theorem formalDir_of_not_allowed {s : Settings} {p : String} (h : s.lookup key = some (.string p))
    (hp : allowed p = false) : formalDir s = none := by
  simp [formalDir, h, hp]

/-- A value of `formalDir` that is not a string is an error. -/
theorem formalDir_of_other {s : Settings} (h : s.lookup key = some .other) : formalDir s = none := by
  simp [formalDir, h]

/-- Every component of the directory of the formal base is allowed. -/
theorem componentAllowed_of_formalDir {s : Settings} {cs : List String} (h : formalDir s = some cs) :
    ∀ c ∈ cs, componentAllowed c = true := by
  unfold formalDir at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp [componentAllowed]
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      simpa [allowed] using ‹allowed _ = true›
    · cases h
  · cases h

/-- The directory of the formal base has at least one component. -/
theorem ne_nil_of_formalDir {s : Settings} {cs : List String} (h : formalDir s = some cs) : cs ≠ [] := by
  unfold formalDir at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      exact components_ne_nil _
    · cases h
  · cases h

/-- The directory that Kukw reads is the one that `formalDir` gives. -/
theorem formalDir_of_readDir {s : Settings} {isLink : List String → Bool} {cs : List String}
    (h : readDir s isLink = some cs) : formalDir s = some cs ∧ firstLink isLink [] cs = none := by
  unfold readDir at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i cs' hdir hlink
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨hdir, by simpa using hlink⟩

/--
Kukw reads a directory of the formal base exactly when `formalDir` gives it and
neither it nor a directory between it and the root of the project is a symbolic
link.
-/
theorem readDir_eq_some_iff {s : Settings} {isLink : List String → Bool} {cs : List String} :
    readDir s isLink = some cs ↔
      formalDir s = some cs ∧ ∀ k < cs.length, isLink (cs.take (k + 1)) = false := by
  constructor
  · intro h
    obtain ⟨hdir, hl⟩ := formalDir_of_readDir h
    exact ⟨hdir, by simpa using firstLink_eq_none_iff.mp hl⟩
  · rintro ⟨hdir, hall⟩
    have hl : firstLink isLink [] cs = none := firstLink_eq_none_iff.mpr (by simpa using hall)
    simp [readDir, hdir, hl]

/--
The directory of the formal base that Kukw reads, given which directories below
the root of the project are symbolic links in a file system, resolves in the
root strictly below it, also when the file system follows symbolic links: to
the root followed by one or more names.
-/
theorem inside_root {s : Settings} {links : Links} {root cs : List String}
    (h : readDir s (fun p => (links (root ++ p)).isSome) = some cs) (n : Nat) :
    ∃ rest, rest ≠ [] ∧ resolve links n root cs = some (root ++ rest) := by
  obtain ⟨hdir, hl⟩ := formalDir_of_readDir h
  refine ⟨cs, ne_nil_of_formalDir hdir, ?_⟩
  simpa using resolve_of_firstLink (d := []) (componentAllowed_of_formalDir hdir) hl n

/-- Settings that give `formalDir` the same value give the same directory of the formal base: other keys do not change it. -/
theorem formalDir_congr {s t : Settings} (h : s.lookup key = t.lookup key) : formalDir s = formalDir t := by
  simp [formalDir, h]

/-- A key other than `formalDir` does not change the directory of the formal base. -/
theorem formalDir_cons {k : String} (hk : k ≠ key) (v : Value) (s : Settings) :
    formalDir ((k, v) :: s) = formalDir s := by
  apply formalDir_congr
  have : (key == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
  simp [List.lookup, this]

end FormalBaseDir

end

section
open FormalBaseDir

formalizes plain_path with PlainPath
formalizes formal_base_dir with Dir

formalizes PROJ_001.default_dir as formalDir [] = some ["formal"] with formalDir_nil
formalizes PROJ_001.default_dir
  as ∀ s : Settings, s.lookup key = none → formalDir s = some ["formal"]
  with formalDir_of_lookup_none
formalizes PROJ_001.reads_formal_dir
  as ∀ (s : Settings) (isLink : List String → Bool) (cs : List String),
    readDir s isLink = some cs ↔
      formalDir s = some cs ∧ ∀ k < cs.length, isLink (cs.take (k + 1)) = false
  with readDir_eq_some_iff
formalizes PROJ_001.reads_formal_dir
  as ∀ (s : Settings) (p : String), s.lookup key = some (.string p) → allowed p = true →
    formalDir s = some (components p)
  with formalDir_of_allowed

formalizes PROJ_001.accepts_path
  as ∀ p : String, (∀ c ∈ components p, c ≠ "" ∧ c ≠ "." ∧ c ≠ "..") → allowed p = true
  with allowed_of_components
formalizes PROJ_001.accepts_path as ∀ p : String, components p ≠ [] with components_ne_nil
formalizes PROJ_001.rejects_other_path
  as ∀ p : String, allowed p = true → ∀ c ∈ components p, c ≠ "" ∧ c ≠ "." ∧ c ≠ ".."
  with components_of_allowed
formalizes PROJ_001.rejects_other_path as ∀ p : String, allowed ("/" ++ p) = false with allowed_slash_append
formalizes PROJ_001.rejects_other_path as allowed "" = false with allowed_empty
formalizes PROJ_001.rejects_other_path
  as ∀ (s : Settings) (p : String), s.lookup key = some (.string p) → allowed p = false →
    formalDir s = none
  with formalDir_of_not_allowed

formalizes PROJ_001.rejects_other_path
  as ∀ s : Settings, s.lookup key = some .other → formalDir s = none
  with formalDir_of_other

formalizes PROJ_001.no_symlink
  as ∀ (s : Settings) (isLink : List String → Bool) (cs : List String),
    readDir s isLink = some cs ↔
      formalDir s = some cs ∧ ∀ k < cs.length, isLink (cs.take (k + 1)) = false
  with readDir_eq_some_iff
formalizes PROJ_001.no_symlink
  as ∀ (isLink : List String → Bool) (d cs : List String),
    firstLink isLink d cs = none ↔ ∀ k < cs.length, isLink (d ++ cs.take (k + 1)) = false
  with firstLink_eq_none_iff
formalizes PROJ_001.no_symlink
  as ∀ (isLink : List String → Bool) (d cs p : List String), firstLink isLink d cs = some p →
    ∃ k < cs.length, p = d ++ cs.take (k + 1) ∧ isLink p = true ∧
      ∀ j < k, isLink (d ++ cs.take (j + 1)) = false
  with firstLink_eq_some

formalizes PROJ_001.inside_root
  as ∀ (s : Settings) (links : Links) (root cs : List String),
    readDir s (fun p => (links (root ++ p)).isSome) = some cs →
    ∀ n : Nat, ∃ rest, rest ≠ [] ∧ resolve links n root cs = some (root ++ rest)
  with inside_root

formalizes PROJ_001.unknown_keys_ignored
  as ∀ s t : Settings, s.lookup key = t.lookup key → formalDir s = formalDir t
  with formalDir_congr
formalizes PROJ_001.unknown_keys_ignored
  as ∀ (k : String), k ≠ key → ∀ (v : Value) (s : Settings), formalDir ((k, v) :: s) = formalDir s
  with formalDir_cons

end
