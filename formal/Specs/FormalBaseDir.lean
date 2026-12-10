module

public import Kukw.TraceLink
public import Requirements.Proj

/-!
# Spec: the directory of the formal base

Where Kukw finds the formal base of a project, as Lean functions on the settings
of `kukw.config.toml` and on paths. A path is the list of its components, and a
directory is the list of the names of the directories from the root of the file
system down to it. Resolving a path gives `.` and `..` their meaning, as the
file system does without following symbolic links. Reading the file and its
TOML is at the boundary of the spec: the settings are the keys of the file with
their values, and a project without the file has none. The tests of the
implementation check the claim of each theorem with representative values.

The links at the end of the module state, for each theorem, the proposition
that formalizes an acceptance criterion of `PROJ_001`.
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

/-- Whether `formalDir` may be the path `p`: every component of it is allowed. -/
@[expose] def allowed (p : String) : Bool :=
  (components p).all componentAllowed

/-- Resolves the component `c` in the directory `d`: the empty component and `.` stay in it, `..` goes up, and any other name goes down. -/
@[expose] def step (d : List String) (c : String) : List String :=
  if c = "" ∨ c = "." then d else if c = ".." then d.dropLast else d ++ [c]

/-- Resolves the components `cs` of a relative path in the directory `d`. -/
@[expose] def resolve (d : List String) (cs : List String) : List String :=
  cs.foldl step d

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

/-- An absolute path, which starts with `/`, is not allowed: its first component is empty. -/
theorem allowed_slash_append (p : String) : allowed ("/" ++ p) = false := by
  simp [allowed, components, splitSlash, componentAllowed]

/-- The empty path is not allowed. -/
theorem allowed_empty : allowed "" = false := by
  simp [allowed, components, splitSlash, componentAllowed]

/-- Resolving components that are allowed goes down through each of them in turn. -/
theorem resolve_of_all {d : List String} {cs : List String}
    (h : ∀ c ∈ cs, componentAllowed c = true) : resolve d cs = d ++ cs := by
  induction cs generalizing d with
  | nil => simp [resolve]
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    simp only [componentAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    have hstep : step d c = d ++ [c] := by simp [step, hc]
    simp only [resolve, List.foldl_cons, hstep] at ih ⊢
    rw [ih (fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))]
    simp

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

/--
The directory of the formal base, resolved in the root of the project, is
strictly below it: the root followed by one or more names.
-/
theorem inside_root {s : Settings} {cs : List String} (h : formalDir s = some cs)
    (root : List String) : ∃ rest, rest ≠ [] ∧ resolve root cs = root ++ rest :=
  ⟨cs, ne_nil_of_formalDir h, resolve_of_all (componentAllowed_of_formalDir h)⟩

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

formalizes PROJ_001.formal_dir as formalDir [] = some ["formal"] with formalDir_nil
formalizes PROJ_001.formal_dir
  as ∀ s : Settings, s.lookup key = none → formalDir s = some ["formal"]
  with formalDir_of_lookup_none
formalizes PROJ_001.formal_dir
  as ∀ (s : Settings) (p : String), s.lookup key = some (.string p) → allowed p = true →
    formalDir s = some (components p)
  with formalDir_of_allowed

formalizes PROJ_001.path_form
  as ∀ p : String, allowed p = true ↔ ∀ c ∈ components p, c ≠ "" ∧ c ≠ "." ∧ c ≠ ".."
  with allowed_iff
formalizes PROJ_001.path_form as ∀ p : String, components p ≠ [] with components_ne_nil
formalizes PROJ_001.path_form as ∀ p : String, allowed ("/" ++ p) = false with allowed_slash_append
formalizes PROJ_001.path_form as allowed "" = false with allowed_empty
formalizes PROJ_001.path_form
  as ∀ (s : Settings) (p : String), s.lookup key = some (.string p) → allowed p = false →
    formalDir s = none
  with formalDir_of_not_allowed

formalizes PROJ_001.inside_root
  as ∀ (s : Settings) (cs : List String), formalDir s = some cs →
    ∀ root : List String, ∃ rest, rest ≠ [] ∧ resolve root cs = root ++ rest
  with inside_root

formalizes PROJ_001.unknown_keys_ignored
  as ∀ s t : Settings, s.lookup key = t.lookup key → formalDir s = formalDir t
  with formalDir_congr
formalizes PROJ_001.unknown_keys_ignored
  as ∀ (k : String), k ≠ key → ∀ (v : Value) (s : Settings), formalDir ((k, v) :: s) = formalDir s
  with formalDir_cons

end
