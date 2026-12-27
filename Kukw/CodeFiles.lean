module

public import Lake.Toml
public import Kukw.FormalBaseDir

/-!
# The files of the implementation and the tests

The setting `code` of `kukw.config.toml`, which `Kukw.Config` reads: the files
of the implementation and the tests of a project, named with glob patterns
relative to the root of the project, each entry with the line comment of its
files.

```toml
[[code]]
files = ["src/**/*.lean", "!src/Generated/**"]
lineComment = "--"
```

`Kukw.CodeFiles.find` finds the files below the root of the project, without
following symbolic links.
-/

public section

namespace Kukw.CodeFiles

open Lean

/-- The key of the setting that names the files of the implementation and the tests. -/
def key : Name := `code

/-- The keys of an entry of `code`. -/
def entryKeys : List Name := [`files, `lineComment]

/-! ## Matching -/

-- kukw: implements code_pattern_component; follows CodeFiles.Pattern.Component
/-- A component of a pattern, such as `*.lean`. The components of a path, which it matches, are plain strings. -/
abbrev Pattern.Component := String

-- kukw: implements PROJ_002.hidden; follows CodeFiles.hidden_of_componentMatches
/-- Whether a component of a path is hidden: it starts with `.`, such as `.git`. -/
def hidden (c : String) : Bool :=
  c.toList.head? == some '.'

-- kukw: implements PROJ_002.matching; follows CodeFiles.wild_nil, CodeFiles.wild_star, CodeFiles.wild_char
/--
Whether the characters `cs` of a component match the characters `ps` of a
component of a pattern, where `*` matches any sequence of characters and every
other character matches itself.
-/
def wild : List Char → List Char → Bool
  | [], cs => cs.isEmpty
  | '*' :: ps, cs =>
    wild ps cs || match cs with
      | [] => false
      | _ :: cs' => wild ('*' :: ps) cs'
  | _ :: _, [] => false
  | p :: ps, c :: cs => p == c && wild ps cs
termination_by ps cs => ps.length + cs.length

-- kukw: implements PROJ_002.matching, PROJ_002.hidden; follows CodeFiles.componentMatches_iff
/--
Whether the component `c` of a path matches the component `p` of a pattern:
`*` matches any sequence of characters, and a hidden component is matched only
by a component of a pattern that is hidden too.
-/
def componentMatches (p : Pattern.Component) (c : String) : Bool :=
  (!hidden c || hidden p) && wild p.toList c.toList

/-- The component of a pattern that matches zero or more components. -/
def doubleStar : Pattern.Component := "**"

-- kukw: implements PROJ_002.matching, PROJ_002.hidden; follows CodeFiles.pathMatches_nil, CodeFiles.pathMatches_doubleStar, CodeFiles.pathMatches_cons
/--
Whether the path `cs` matches the components `ps` of a pattern: `**` matches
zero or more components that are not hidden, and every other component of the
pattern matches one component of the path.
-/
def pathMatches : List Pattern.Component → List String → Bool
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

-- kukw: implements PROJ_002.unsearchable_directory
/--
Whether a path below the directory `dir` may match the components `ps` of a
pattern, so that the directory is searched. It is true whenever a path below
`dir` matches, and may be true when none does.
-/
def mayMatchBelow : List Pattern.Component → List String → Bool
  | _, [] => true
  | [], _ :: _ => false
  | p :: ps, c :: cs =>
    if p = doubleStar then (!hidden c && mayMatchBelow (p :: ps) cs) || mayMatchBelow ps (c :: cs)
    else componentMatches p c && mayMatchBelow ps cs
termination_by ps cs => ps.length + cs.length

/-! ## Patterns and entries -/

-- kukw: implements code_pattern; follows CodeFiles.Pattern
/-- A pattern of `files`. -/
structure Pattern where
  /-- The pattern as it is written, such as `!src/Generated/**`. -/
  text : String
  /-- Whether the pattern starts with `!`, so that it excludes the files it matches. -/
  exclude : Bool
  /-- The components of the pattern after `!`, such as `["src", "Generated", "**"]`. -/
  components : List Pattern.Component
  deriving BEq, Repr, Inhabited

/-- Whether the pattern `p` matches the path `path`, given as its components. -/
def Pattern.matches (p : Pattern) (path : List String) : Bool :=
  pathMatches p.components path

-- kukw: implements PROJ_002.accepts_pattern, PROJ_002.rejects_other_pattern; follows CodeFiles.readPattern_of_allowed, CodeFiles.readPattern_exclude_of_allowed, CodeFiles.readPattern_of_not_allowed, CodeFiles.readPattern_exclude_of_not_allowed
/--
The pattern written as `s`: a pattern that excludes files when `s` starts with
`!`, and whose components are those of the rest of `s`, or `none` when the rest
is not a path of one or more components, none of which is empty, `.` or `..`.
-/
def readPattern (s : String) : Option Pattern :=
  let (exclude, rest) := match s.toList with
    | '!' :: cs => (true, String.ofList cs)
    | _ => (false, s)
  (FormalBaseDir.PlainPath.read? rest).map fun path => { text := s, exclude, components := path.components }

-- kukw: implements PROJ_002.accepts_code, PROJ_002.rejects_other_code; follows CodeFiles.readEntry_of_lineComment
/-- Whether `c` may be the line comment of an entry: it is not empty and has no whitespace. -/
def lineCommentAllowed (c : String) : Bool :=
  !c.isEmpty && c.toList.all (!·.isWhitespace)

-- kukw: implements code_entry; follows CodeFiles.Entry
/-- An entry of `code`: its patterns and the line comment of the files it selects. -/
structure Entry where
  /-- The patterns of `files`, in the order written. -/
  patterns : Array Pattern
  /-- The line comment of `lineComment`, such as `--`. -/
  lineComment : String
  deriving BEq, Repr, Inhabited

-- kukw: implements PROJ_002.selects; follows CodeFiles.selects_iff
/--
Whether the entry `e` selects the path `path`: a pattern of the entry without
`!` matches it, and no pattern of the entry with `!` matches it.
-/
def Entry.selects (e : Entry) (path : List String) : Bool :=
  e.patterns.any (fun p => !p.exclude && p.matches path) && !e.patterns.any (fun p => p.exclude && p.matches path)

/-! ## Reading the setting -/

/-- The message for a value of `code` that is not an array of tables. -/
private def notEntries : String :=
  "`code` must be an array of tables, each written as `[[code]]` with `files` and `lineComment`"

-- kukw: implements PROJ_002.accepts_code, PROJ_002.rejects_other_code; follows CodeFiles.readEntry_of_allowed, CodeFiles.readEntry_some
/-- The entry of the table `t` of `code`, or an error that says what is wrong with it, without naming the file. -/
def readEntry (t : Lake.Toml.Table) : Except String Entry := do
  let texts ← match t.find? `files with
    | some (.array _ vs) => vs.mapM fun
      | .string _ s => pure s
      | _ => throw "`files` in `code` must be an array of strings"
    | some _ => throw "`files` in `code` must be an array of strings"
    | none => throw "an entry of `code` has no `files`"
  let patterns ← texts.mapM fun s => match readPattern s with
    | some p => pure p
    | none => throw s!"the pattern {s.quote} in `code` is not allowed: after an optional `!`, a pattern must be a path relative to the root of the project, of one or more components separated by `/`, none of which is empty, `.` or `..`"
  unless patterns.any (!·.exclude) do
    let shown := ", ".intercalate (texts.toList.map (·.quote))
    throw s!"an entry of `code` with the files [{shown}] has no pattern without `!`, so it selects no file"
  let lineComment ← match t.find? `lineComment with
    | some (.string _ c) => pure c
    | some _ => throw "`lineComment` in `code` must be a string"
    | none => throw "an entry of `code` has no `lineComment`"
  unless lineCommentAllowed lineComment do
    throw s!"`lineComment` in `code` is {lineComment.quote}, but it must be a non-empty string without whitespace"
  return { patterns, lineComment }

-- kukw: implements PROJ_002.rejects_other_code, PROJ_002.not_set; follows CodeFiles.codeFiles_nil
/--
The entries that the value `v` of `code` names, or none when `code` is missing,
or an error that says why `v` is not an array of entries, without naming the
file.
-/
def read : Option Lake.Toml.Value → Except String (Array Entry)
  | none => .ok #[]
  | some (.array _ vs) => vs.mapM fun
    | .table' _ t => readEntry t
    | _ => throw notEntries
  | some _ => .error notEntries

-- kukw: implements PROJ_001.unknown_keys_warned
/-- The keys of the entries of the value `v` of `code` that Kukw does not know, such as `code.file`, each once. -/
def unknownKeys : Option Lake.Toml.Value → Array String
  | some (.array _ vs) => vs.foldl (init := #[]) fun keys v =>
    match v with
    | .table' _ t => (t.keys.filter (! entryKeys.contains ·)).foldl (init := keys) fun keys k =>
      let shown := s!"code.{Lake.Toml.ppKey k}"
      if keys.contains shown then keys else keys.push shown
    | _ => keys
  | _ => #[]

/-! ## Finding the files -/

-- kukw: implements PROJ_002.one_line_comment; follows CodeFiles.lineCommentOf_none
/--
How Kukw reads the file at the path `path`, outside the directory of the formal
base: `.ok (some c)` when the entries `entries` select it with the line comment
`c`, `.ok none` when none selects it, and the line comments of the entries that
select it when they differ, which is an error.
-/
def lineCommentOf (entries : Array Entry) (path : List String) : Except (Array String) (Option String) :=
  let comments := (entries.filter (·.selects path)).map (·.lineComment)
  match comments[0]? with
  | none => .ok none
  | some c =>
    if comments.all (· == c) then .ok (some c)
    else .error (comments.foldl (init := #[]) fun cs c => if cs.contains c then cs else cs.push c)

/-- A pattern that is not used. -/
structure Unused where
  /-- The pattern as it is written. -/
  text : String
  /--
  For a pattern with `!`, which excludes no file that a pattern of its own
  entry without `!` matches, the position of its entry in `code`, from 1.
  `none` for a pattern without `!`, which matches no file.
  -/
  entry : Option Nat := none
  deriving BEq, Repr, Inhabited

/-- What `find` found. -/
structure Found where
  /-- The files to read, each as the components of its path relative to the root of the project, with its line comment, in the order of their paths. -/
  files : Array (List String × String) := #[]
  /--
  The patterns that are not used, in the order of the entries: those without
  `!` that match no file, each text once, and those with `!` that exclude no
  file that a pattern of their own entry without `!` matches, once for each entry.
  -/
  unmatched : Array Unused := #[]
  deriving Repr, Inhabited

/-- The path of the components `cs`, relative to the directory `root`. -/
private def pathOf (root : System.FilePath) (cs : List String) : System.FilePath :=
  cs.foldl (fun (p : System.FilePath) (c : String) => p / c) root

/--
The regular files below the directory `dir` of the root of the project `root`,
given as the components of their paths relative to `root`, that a pattern among
`patterns` matches, in the order of their paths. `find` passes only the patterns
without `!`. It does not follow symbolic links, does not search the directory of
the formal base `formalDir`, and searches only the directories below which a
pattern may match.
-/
private partial def search (root : System.FilePath) (patterns : Array Pattern) (formalDir : FormalBaseDir.PlainPath) (dir : List String)
    (found : Array (List String)) : IO (Array (List String)) := do
  let names := ((← (pathOf root dir).readDir).map (·.fileName)).qsort (· < ·)
  let mut found := found
  for name in names do
    let path := dir ++ [name]
    if formalDir.components.isPrefixOf path then
      continue
    match (← (pathOf root path).symlinkMetadata).type with
    | .dir =>
      if patterns.any (mayMatchBelow ·.components path) then
        found ← search root patterns formalDir path found
    | .file =>
      if patterns.any (·.matches path) then
        found := found.push path
    | _ => pure ()
  return found

-- kukw: implements PROJ_002.matched_files, PROJ_002.one_line_comment, PROJ_002.no_symlinks, PROJ_002.no_match_warned; follows CodeFiles.mem_codeFiles, CodeFiles.codeFiles_eq_none
/--
Finds the files of the implementation and the tests that the entries `entries`
select below the root of the project `root`, outside the directory of the formal
base `formalDir`, and the patterns that are not used. Returns an error that
says which file entries with different line comments select, without naming
`kukw.config.toml`, and an error of the file system as it is thrown.
-/
def find (root : System.FilePath) (entries : Array Entry) (formalDir : FormalBaseDir.PlainPath) :
    IO (Except String Found) := do
  let included := (entries.flatMap (·.patterns)).filter (!·.exclude)
  if included.isEmpty then
    return .ok {}
  let paths ← search root included formalDir [] #[]
  let mut files := #[]
  for path in paths do
    match lineCommentOf entries path with
    | .ok (some c) => files := files.push (path, c)
    | .ok none => pure ()
    | .error cs =>
      let shown := ", ".intercalate (cs.map (·.quote)).toList
      return .error s!"the file {"/".intercalate path} is selected by entries of `code` with different line comments: {shown}"
  let unused (e : Entry) (p : Pattern) : Bool :=
    if p.exclude then !paths.any fun f => p.matches f && e.patterns.any fun q => !q.exclude && q.matches f
    else !paths.any p.matches
  let unmatched := (entries.zipIdx.foldl (init := #[]) fun us (e, i) => e.patterns.foldl (init := us) fun us p =>
    let u : Unused := { text := p.text, entry := if p.exclude then some (i + 1) else none }
    if unused e p && !us.contains u then us.push u else us)
  return .ok { files, unmatched }

end Kukw.CodeFiles

end
