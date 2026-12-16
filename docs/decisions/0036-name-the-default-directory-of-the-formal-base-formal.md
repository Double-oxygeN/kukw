---
status: accepted
date: 2026-12-16
---

# Name the default directory of the formal base `formal/`

## Context and Problem Statement

The formal base of a project is a Lean package of its own in a directory at the root of the project, which a project can set and which has a default.
Kukw keeps its local working state in `.kukw/` at the root of the project.
What is the default directory of the formal base?

## Decision Drivers

* The name says what the directory holds.
* The name does not clash with other directories of a project, also on file systems that ignore case.

## Considered Options

* `formal/`
* `kukw/`

## Decision Outcome

Chosen option: "`formal/`", because it says what the directory holds and clashes with neither `.kukw/` nor a directory `Kukw/`.
The directory is described in [docs/formal-base.md](../formal-base.md#directory), and its setting is stated by `PROJ_001`.

### Consequences

* Good, because a project that uses the default needs no setting.
* Bad, because a project that already uses `formal/` for something else has to set another directory.

## Pros and Cons of the Options

### `formal/`

* Good, because it says that the directory holds the formal side of the project.
* Neutral, because a project that already uses `formal/` sets another directory.

### `kukw/`

* Good, because it says which tool the directory belongs to.
* Bad, because it is easily confused with `.kukw/`, and on file systems that ignore case, such as the default ones of macOS and Windows, it clashes with a directory `Kukw/`.
