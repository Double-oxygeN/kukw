---
status: accepted
date: 2026-12-16
---

# Name the files of the implementation and the tests with glob patterns

## Context and Problem Statement

The implementation and the tests of a project link to its requirements, acceptance criteria and spec declarations with `kukw:` line comments, which Kukw reads to check them.
To do so, Kukw has to know which files of a project hold its implementation and its tests, and which line comment each of them uses, such as `--` in Lean or `#` in Python.
Kukw assumes neither a version control system nor a language of the implementation, and the settings of a project are kept in `kukw.config.toml` at its root.
How does a project name the files of its implementation and its tests, and their line comments?

## Decision Drivers

* The rules hold for every target project, in any language and with or without a version control system.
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
The setting `code` is stated by `PROJ_002`.

### Consequences

* Good, because a project in any language, or in several, names its files with one form, and no language is built into Kukw.
* Good, because a project leaves out vendored or generated code with a pattern with `!`, without listing the rest.
* Good, because the meaning of the patterns is defined on paths in Lean, so the spec of the setting proves which files are read.
* Bad, because a project names its files once more, in addition to the configuration of its build or its version control system.
* Neutral, because the patterns know only `*` and `**`, so a project that needs `?`, `[...]` or `{...}` writes several patterns.

## Pros and Cons of the Options

### Glob patterns in an array of tables, each with its line comment

* Good, because one entry names exactly the files of one line comment, wherever they are.
* Good, because glob patterns are familiar from other tools.
* Bad, because Kukw matches the patterns itself, as Lean has no library for them.

### Paths with a table of line comments by extension

* Good, because it needs no matching of patterns.
* Bad, because files with the same extension and different line comments, or files without an extension, cannot be named.
* Bad, because a part below a path cannot be left out.

### A table for each language, with paths, extensions and its line comment

* Good, because it needs no matching of patterns, and the same extension can have another line comment in another place.
* Bad, because a part below a path cannot be left out, and a single file is named only by its directory and extension.

### The files that a version control system tracks, with built-in line comments

* Good, because a project needs no setting.
* Bad, because it assumes a version control system, such as git, and a table of languages built into Kukw.
* Bad, because it reads every tracked file, including documents with examples of `kukw:` comments.

## More Information

This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit).
