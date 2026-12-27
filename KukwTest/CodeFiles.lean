module

import Lean.Elab.Command
import Kukw.CodeFiles
meta import Lean.Elab.Command
meta import Kukw.CodeFiles

/-!
Tests for `Kukw.CodeFiles`.

The functions are tested against the spec `CodeFiles` in the formal base: each
test checks the claims of the theorems that its `kukw:` comment names after
`checks`, with representative values. How the setting is read from the text of
`kukw.config.toml` is tested in `KukwTest.Config`, and how `kukw check-links`
finds the files in a project in `scripts/test-code-files.py`.
-/

open Kukw.CodeFiles

/-- Whether the component `c` matches the pattern component `p`, as characters only. -/
meta def wildS (p c : String) : Bool :=
  wild p.toList c.toList

/-- The components of a path written with `/`. -/
meta def path (s : String) : List String :=
  s.splitOn "/"

/-- The pattern written as `s`, which must be allowed. -/
meta def pat (s : String) : Pattern :=
  (readPattern s).get!

/-- The entry of the patterns written as `files`, with the line comment `c`. -/
meta def entry (files : List String) (c : String := "--") : Entry :=
  { patterns := (files.map pat).toArray, lineComment := c }

/-- How `lineCommentOf` reads the file at `f`, shown as the line comment, `none`, or the line comments in conflict. -/
meta def commentOf (entries : Array Entry) (f : String) : String :=
  match lineCommentOf entries (path f) with
  | .ok (some c) => c
  | .ok none => "none"
  | .error cs => s!"conflict {cs}"

/-! ## Components -/

-- A pattern component without characters matches only the empty sequence.
-- kukw: tests PROJ_002.matching; checks CodeFiles.wild_nil
#guard wildS "" "" && !wildS "" "a"

-- `*` matches any sequence of characters, and `*` alone matches every component.
-- kukw: tests PROJ_002.matching; checks CodeFiles.wild_star, CodeFiles.wild_star_nil
#guard ["", "a", "Cli.lean", "a*b", "x/y"].all (wildS "*")
#guard wildS "*.lean" "Cli.lean" && wildS "*.lean" ".lean" && !wildS "*.lean" "Cli.py" &&
  !wildS "*.lean" "Cli.lean.bak"
#guard wildS "a*b*c" "abc" && wildS "a*b*c" "aXXbYYc" && wildS "*b" "abb" && !wildS "a*b*c" "acb"

-- Every other character matches itself only: `?`, `[...]` and `{...}` have no special meaning.
-- kukw: tests PROJ_002.matching; checks CodeFiles.wild_char
#guard wildS "Main.lean" "Main.lean" && !wildS "Main.lean" "main.lean" && !wildS "abc" "ab" &&
  !wildS "ab" "abc"
#guard wildS "a?c" "a?c" && !wildS "a?c" "abc" && !wildS "[ab]" "a" && wildS "[ab]" "[ab]" &&
  !wildS "{a,b}" "a"

-- A hidden component is matched only by a hidden pattern component.
-- kukw: tests PROJ_002.hidden; checks CodeFiles.componentMatches_iff, CodeFiles.hidden_of_componentMatches
#guard !componentMatches "*" ".git" && !componentMatches "*git" ".git" &&
  componentMatches ".*" ".git" && componentMatches ".git" ".git" && componentMatches "*" "git"
#guard hidden ".lake" && !hidden "lake" && !hidden "a.b" && !hidden ""

/-! ## Paths -/

-- A pattern without components matches only the empty path.
-- kukw: tests PROJ_002.matching; checks CodeFiles.pathMatches_nil
#guard pathMatches [] [] && !pathMatches [] ["a"]

-- `**` matches zero or more components that are not hidden.
-- kukw: tests PROJ_002.matching, PROJ_002.hidden; checks CodeFiles.pathMatches_doubleStar
#guard (pat "Kukw/**/*.lean").matches (path "Kukw/Cli.lean") &&
  (pat "Kukw/**/*.lean").matches (path "Kukw/Requirement/Basic.lean") &&
  (pat "Kukw/**").matches (path "Kukw/a/b/c.txt") && (pat "**").matches (path "a")
#guard !(pat "**/*.lean").matches (path ".lake/packages/x.lean") &&
  !(pat "src/**/*.lean").matches (path "src/.hidden/x.lean") &&
  (pat ".lake/**/*.lean").matches (path ".lake/packages/x.lean") &&
  (pat "src/.hidden/**").matches (path "src/.hidden/x.lean")

-- Another component of a pattern matches one component of the path.
-- kukw: tests PROJ_002.matching; checks CodeFiles.pathMatches_cons
#guard (pat "scripts/*.py").matches (path "scripts/run-tests.py") &&
  !(pat "scripts/*.py").matches (path "scripts/sub/x.py") &&
  !(pat "scripts/*.py").matches (path "scripts") && !(pat "Main.lean").matches (path "src/Main.lean")

/-! ## Patterns -/

-- A pattern without `!` is read into its components, and one with `!` excludes files.
-- kukw: tests PROJ_002.accepts_pattern; checks CodeFiles.readPattern_of_allowed, CodeFiles.readPattern_exclude_of_allowed
#guard readPattern "src/**/*.lean" ==
  some { text := "src/**/*.lean", exclude := false, components := ["src", "**", "*.lean"] }
#guard readPattern "!src/vendor/**" ==
  some { text := "!src/vendor/**", exclude := true, components := ["src", "vendor", "**"] }
#guard readPattern "a/!b" == some { text := "a/!b", exclude := false, components := ["a", "!b"] }

-- A pattern that is not a path of allowed components, after an optional `!`, is not allowed.
-- kukw: tests PROJ_002.rejects_other_pattern; checks CodeFiles.components_of_readPattern, CodeFiles.readPattern_of_not_allowed, CodeFiles.readPattern_exclude_of_not_allowed
#guard ["", "!", "/abs", "!/abs", "a//b", "a/", "../x", "./x", "src/./x", "!../x", "!!x/.."].all
  fun s => readPattern s == none

-- A line comment is allowed when it is not empty and has no whitespace.
-- kukw: tests PROJ_002.accepts_code, PROJ_002.rejects_other_code; checks CodeFiles.readEntry_some, CodeFiles.readEntry_of_lineComment
#guard ["--", "#", "//", ";", "REM"].all lineCommentAllowed &&
  ["", " ", "-- ", "a b", "\t#"].all (!lineCommentAllowed ·)

/-! ## Entries -/

-- An entry selects a path that a pattern without `!` matches and no pattern with `!` matches.
-- kukw: tests PROJ_002.selects; checks CodeFiles.selects_iff
#guard (entry ["src/**/*.py", "!src/vendor/**"]).selects (path "src/a.py") &&
  !(entry ["src/**/*.py", "!src/vendor/**"]).selects (path "src/vendor/x.py") &&
  !(entry ["src/**/*.py", "!src/vendor/**"]).selects (path "src/a.lean") &&
  !(entry ["src/**/*.py", "!src/vendor/**"]).selects (path "src/vendor")

-- The order of the patterns does not matter.
-- kukw: tests PROJ_002.selects; checks CodeFiles.selects_perm
#guard [path "src/a.py", path "src/vendor/x.py", path "src/b/c.py"].all fun p =>
  (entry ["src/**/*.py", "!src/vendor/**"]).selects p == (entry ["!src/vendor/**", "src/**/*.py"]).selects p

/-! ## Line comments -/

-- A file is read with the line comment of the entries that select it, and not read when none does.
-- kukw: tests PROJ_002.matched_files, PROJ_002.selects; checks CodeFiles.lineCommentOf_some
#guard commentOf #[entry ["**/*.lean"], entry ["scripts/*.py"] "#"] "Kukw/Cli.lean" == "--"
#guard commentOf #[entry ["**/*.lean"], entry ["scripts/*.py"] "#"] "scripts/a.py" == "#"
#guard commentOf #[entry ["**/*.lean"], entry ["scripts/*.py"] "#"] "README.md" == "none"
#guard commentOf #[entry ["**/*.lean"], entry ["Main.lean"]] "Main.lean" == "--"
-- A pattern with `!` excludes files only from its own entry.
#guard commentOf #[entry ["**/*.lean", "!Gen/**"], entry ["Gen/*.lean"]] "Gen/a.lean" == "--"

-- A file that entries with different line comments select is an error that names the line comments.
-- kukw: tests PROJ_002.one_line_comment; checks CodeFiles.lineCommentOf_none, CodeFiles.codeFiles_eq_none
#guard commentOf #[entry ["**/*.lean"], entry ["Main.lean"] "//", entry ["*.lean"] "//"] "Main.lean" ==
  "conflict #[--, //]"
#guard commentOf #[entry ["**/*.lean"], entry ["Main.lean", "!Main.lean"] "//"] "Main.lean" == "--"

-- Without entries, no file is searched or read.
-- kukw: tests PROJ_002.not_set; checks CodeFiles.codeFiles_nil
run_cmd do
  let found ← (find "." #[] { components := ["formal"] } : IO _)
  unless found matches .ok { files := #[], unmatched := #[] } do
    throwError "expected no files without entries"

/-! ## Searching directories -/

-- A directory is searched whenever a path below it may match.
#guard [("Kukw/**/*.lean", "Kukw/Requirement/Basic.lean"), ("**", "a/b/c"), ("scripts/*.py", "scripts/x.py"),
    (".lake/**/*.lean", ".lake/p/x.lean"), ("a/**/b/**/c.txt", "a/x/b/y/z/c.txt")].all fun (p, f) =>
  let cs := path f
  (pat p).matches cs && (List.range cs.length).all fun n => mayMatchBelow (pat p).components (cs.take n)
-- A directory below which no path matches is not searched.
#guard !mayMatchBelow (pat "Kukw/**/*.lean").components ["KukwTest"] &&
  !mayMatchBelow (pat "**/*.lean").components [".lake"] &&
  !mayMatchBelow (pat "scripts/*.py").components ["scripts", "sub"] &&
  !mayMatchBelow (pat "Main.lean").components ["Kukw"]

/-! ## Finding the files -/

-- The files that the entries select below the root, outside the directory of the
-- formal base and without hidden directories that no pattern names, each with
-- the line comment of its entry, and the patterns that are not used: those
-- without `!` that match no file, each once, and those with `!` that exclude no
-- file of their entry, once for each entry.
-- kukw: tests PROJ_002.matched_files, PROJ_002.selects, PROJ_002.hidden, PROJ_002.no_match_warned; checks CodeFiles.mem_codeFiles
run_cmd do
  let result ← (IO.FS.withTempDir fun root => do
    for f in ["src/Main.lean", "src/vendor/Lib.lean", "src/.hidden/Secret.lean", "formal/Requirements.lean",
        "scripts/a.py", "scripts/b.lean", "README.md"] do
      let file := (path f).foldl (fun (p : System.FilePath) (c : String) => p / c) root
      IO.FS.createDirAll (file.parent.getD root)
      IO.FS.writeFile file ""
    find root #[entry ["**/*.lean", "!src/vendor/**", "!scripts/**", "!nope/**"], entry ["src/vendor/*.lean"] "//",
      entry ["scripts/*.py", "!nope/**", "!src/**"] "#"] { components := ["formal"] } : IO _)
  match result with
  | .ok found =>
    let expected := #[(path "scripts/a.py", "#"), (path "src/Main.lean", "--"), (path "src/vendor/Lib.lean", "//")]
    unless found.files == expected do
      throwError "expected the files {expected}, got {found.files}"
    -- `!nope/**` is reported for each of its entries, and `!src/**` matches files,
    -- but none that `scripts/*.py` in its own entry matches.
    let unmatched : Array Unused :=
      #[{ text := "!nope/**", entry := some 1 }, { text := "!nope/**", entry := some 3 },
        { text := "!src/**", entry := some 3 }]
    unless found.unmatched == unmatched do
      throwError "expected the unmatched patterns {repr unmatched}, got {repr found.unmatched}"
  | .error e => throwError "expected the files, got the error {e}"
