---
status: accepted
date: 2026-12-11
---

# Name the files of the implementation and the tests with glob patterns in `kukw.config.toml`

## Context and Problem Statement

The implementation and the tests of a project link to its requirements, acceptance criteria and spec declarations with `kukw:` line comments ([decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md), [decision 0009](0009-link-specs-and-tests-to-named-acceptance-criteria.md), [decision 0010](0010-link-implementation-and-tests-to-spec-declarations.md)).
Decision 0009 lets `kukw check-links` read these comments, so that it can report the criteria marked `tested` that no test links to, and check the names in the comments ([#29](https://github.com/Double-oxygeN/kukw/issues/29)).

To do so, Kukw has to know which files of a project hold its implementation and its tests, and which line comment each of them uses, such as `--` in Lean or `#` in Python.
Kukw assumes neither a version control system nor a language of the implementation, and the final form of trace links in code of any language is still open ([#17](https://github.com/Double-oxygeN/kukw/issues/17)).
The settings of a project are kept in `kukw.config.toml` at its root ([decision 0012](0012-call-requirements-and-specs-the-formal-base-and-set-its-directory-in-kukw-config-toml.md)).

How does a project name the files of its implementation and its tests, and their line comments?

## Decision Drivers

* The rules hold for every target project, in any language and with or without a version control system ([decision 0008](0008-word-the-v1-goal-for-every-target-project.md)).
* A project names its files once, in the file that holds its other settings, and a project without the setting still works.
* A project can leave out parts below a directory that it otherwise reads, such as vendored or generated code.
* Kukw does not read directories that a project does not mean, such as `.git`, `.lake` or the formal base, and does not leave the project through symbolic links.
* The rules can be formalized and proved, as the other settings are.

## Considered Options

* Glob patterns in an array of tables, each with its line comment
* Paths with a table of line comments by extension
* A table for each language, with paths, extensions and its line comment
* The files that a version control system tracks, with built-in line comments

## Decision Outcome

Chosen option: "Glob patterns in an array of tables, each with its line comment", because it names any set of files in any language with one form, and its meaning can be stated and proved on paths.

### The setting `code`

```toml
[[code]]
files = ["src/**/*.lean", "!src/Generated/**"]
lineComment = "--"

[[code]]
files = ["scripts/*.py"]
lineComment = "#"
```

* `code` is an array of tables, written as `[[code]]`. Each entry has `files`, an array of patterns with at least one pattern that does not start with `!`, and `lineComment`, a non-empty string without whitespace.
* A pattern is a path relative to the root of the project, after an optional `!`: one or more components separated by `/`, none of which is empty, `.` or `..`, as `formalDir` is. In a component, `*` matches any sequence of characters other than `/`, and a component that is exactly `**` matches zero or more components. Every other character matches itself.
* `*` and `**` do not match a component that starts with `.`. Only a pattern component that itself starts with `.` matches such a component.
* An entry selects a file when the file matches a pattern of the entry without `!` and no pattern of the entry with `!`. The order of the patterns does not matter, and a pattern with `!` excludes files only from its own entry.
* Kukw reads the regular files below the root of the project that an entry selects, except the files in the directory of the formal base, without following symbolic links, each with the line comment of the entries that select it. A file that entries with different line comments select is an error.
* Without the setting, Kukw reads no files.
* A key of an entry other than `files` and `lineComment` is a key that Kukw does not know: it is reported as a warning, as decision 0012 decides for the keys of the file.

### Where it is checked

* The form of `code` is checked by every `kukw` command that reads `kukw.config.toml`, as the form of `formalDir` is.
* The files are found by the commands that read them, now only `kukw check-links`. For each pattern without `!` that matches no file, and each pattern with `!` that excludes no file that a pattern of its own entry without `!` matches, the command prints a warning that names the pattern, and the position of its entry for a pattern with `!`, so that a copy of an exclusion in several entries is reported for each entry from which it excludes nothing. Its exit status does not change.

### Consequences

* Good, because a project in any language, or in several, names its files with one form, and no language is built into Kukw.
* Good, because a project leaves out vendored or generated code with a pattern with `!`, without listing the rest.
* Good, because hidden directories are not read unless a pattern names them, and the formal base and the targets of symbolic links are never read, so the build directories of most tools are left out without a setting.
* Good, because the meaning of the patterns is defined on paths in Lean, so the spec of the setting proves which files are read.
* Bad, because a file whose name starts with `!` cannot be named by a pattern.
* Bad, because an exclusion that applies to every entry is written in each entry.
* Bad, because a project names its files once more, in addition to the configuration of its build or its version control system.
* Neutral, because the patterns know only `*` and `**`, so a project that needs `?`, `[...]` or `{...}` writes several patterns.

### Confirmation

The spec `CodeFiles` in Kukw's formal base proves what the patterns match, which entries select a file, which files are read with which line comment, and when this is an error.
The tests of Kukw run `kukw check-links` in fictional projects, and check its warnings about patterns that match no file and about patterns with `!` that exclude no file of their entry, the error about a file with two line comments, the files that it does not read, and the errors of a wrong `code` with every command.

## Pros and Cons of the Options

### Glob patterns in an array of tables, each with its line comment

The option described in [Decision Outcome](#decision-outcome).

* Good, because one entry names exactly the files of one line comment, wherever they are.
* Good, because glob patterns are familiar from other tools.
* Bad, because Kukw matches the patterns itself, as Lean has no library for them.

### Paths with a table of line comments by extension

```toml
codePaths = ["src", "scripts"]

[lineComments]
lean = "--"
py = "#"
```

* Good, because it needs no matching of patterns.
* Bad, because files with the same extension and different line comments, or files without an extension, cannot be named.
* Bad, because a part below a path cannot be left out.

### A table for each language, with paths, extensions and its line comment

```toml
[[code]]
paths = ["src"]
extensions = ["lean"]
lineComment = "--"
```

* Good, because it needs no matching of patterns, and the same extension can have another line comment in another place.
* Bad, because a part below a path cannot be left out, and a single file is named only by its directory and extension.

### The files that a version control system tracks, with built-in line comments

* Good, because a project needs no setting.
* Bad, because it assumes a version control system, such as git, and a table of languages built into Kukw, which #17 may change.
* Bad, because it reads every tracked file, including documents with examples of `kukw:` comments.

### Further choices

* **The meaning of `!`.** The style of gitignore was considered, where the last pattern that matches decides, so that a later pattern can include a file again. It was not chosen, because the result would depend on the order of the patterns, which makes the spec and its proof heavier, and including a file again is rarely needed. A separate key `exclude` was also considered: it has the same meaning as `!`, and `!` is shorter and familiar from other tools, such as ripgrep.
* **A file with two line comments.** Reading such a file once with each line comment was considered. It was not chosen, because a file has one language, so two line comments are a mistake in the setting.
* **A pattern that matches no file.** Making it an error was considered, so that a misspelled pattern is never missed. It was not chosen, because a project may name files that it does not have yet, such as the tests of a new directory.
* **A pattern with `!` that excludes nothing.** Counting such a pattern as used when it matches any file of the project was considered. It was not chosen, because a mistyped exclusion, such as `!vendor/**` written for `!src/vendor/**`, would then go unnoticed whenever the project has a `vendor/` at its root. Counting it against its own entry also lets Kukw search only the directories that the patterns without `!` may match.

## More Information

The setting and the rules above are the acceptance criteria of `PROJ_002`, clarified in [#85](https://github.com/Double-oxygeN/kukw/issues/85) and in the clarification of [#29](https://github.com/Double-oxygeN/kukw/issues/29).
The check of the `kukw:` comments in the files is `TRACE_005`, which #29 implements.
As decided in decision 0004, the final form of links in code of any target language is decided in [#17](https://github.com/Double-oxygeN/kukw/issues/17), and this record is revisited with it.
