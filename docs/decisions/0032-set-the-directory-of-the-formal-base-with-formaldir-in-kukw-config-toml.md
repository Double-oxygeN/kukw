---
status: accepted
date: 2026-12-16
---

# Set the directory of the formal base with `formalDir` in `kukw.config.toml`

## Context and Problem Statement

The formal base of a project is in the directory `formal/` at its root by default.
A project that already uses `formal/` for something else, or wants its requirements and specs elsewhere, needs to set another directory.
How does a project set the directory of its formal base?

## Decision Drivers

* Kukw finds the formal base of every project the same way, without a configuration when the default is used.
* The directory stays inside the project, so that the project carries all of it with it, and apart from the implementation, so that the implementation does not depend on it.
* A file written for a later version of Kukw, with settings that are added later, can still be read, and a mistake in the file is found, not silently replaced by the default.
* The rules hold for every target project, in any language.

## Considered Options

* A top-level key `formalDir` in `kukw.config.toml` at the root of the project, whose value is a string
* A table `[formal]` with a key `dir` in `kukw.config.toml`

## Decision Outcome

Chosen option: "A top-level key `formalDir` in `kukw.config.toml` at the root of the project, whose value is a string", because it is the shortest form, written in camelCase like the keys of `lakefile.toml`, and later settings can be added as other keys beside it.
The file and the setting are stated by `PROJ_001`.

### Consequences

* Good, because a project can keep its formal base anywhere inside it, and a project that uses the default needs no file.
* Good, because the directory cannot leave the project or be its root, which the spec of the setting proves.
* Bad, because a misspelled `formalDir` falls back to `formal/` with only a warning about an unknown key.
* Bad, because a project cannot keep its formal base outside its root, such as one formal base shared by several repositories.

## Pros and Cons of the Options

### A top-level key `formalDir` in `kukw.config.toml` at the root of the project, whose value is a string

* Good, because it is one line.
* Good, because later settings can be added beside it as other keys.

### A table `[formal]` with a key `dir` in `kukw.config.toml`

* Good, because settings about the formal base could be grouped in the table.
* Bad, because the layout inside the directory is fixed, so no other setting about the formal base is planned for the table.
