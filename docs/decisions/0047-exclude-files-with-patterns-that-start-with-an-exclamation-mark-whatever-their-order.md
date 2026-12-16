---
status: accepted
date: 2026-12-16
---

# Exclude files with patterns that start with `!`, whatever their order

## Context and Problem Statement

A project names the files of its implementation and its tests with glob patterns in the setting `code`, and leaves out parts of them, such as vendored or generated code.
How is a file left out?

## Decision Drivers

* The result does not depend on the order of the patterns.
* The meaning of the patterns can be stated and proved on paths.

## Considered Options

* A pattern with `!` excludes every file it matches from its entry, whatever the order
* The last pattern that matches decides, as in gitignore
* A separate key `exclude`

## Decision Outcome

Chosen option: "A pattern with `!` excludes every file it matches from its entry, whatever the order", because the result then does not depend on the order of the patterns, which keeps the spec and its proof simple, and including a file again is rarely needed.
The patterns are stated by `PROJ_002`.

### Consequences

* Good, because a reader of an entry does not have to follow the order of its patterns.
* Bad, because a file whose name starts with `!` cannot be named by a pattern.

## Pros and Cons of the Options

### A pattern with `!` excludes every file it matches from its entry, whatever the order

* Good, because the result does not depend on the order, and the spec and its proof stay simple.
* Bad, because a file cannot be included again below an excluded directory.

### The last pattern that matches decides, as in gitignore

* Good, because a later pattern can include a file again.
* Bad, because the result depends on the order of the patterns, which makes the spec and its proof heavier, and including a file again is rarely needed.

### A separate key `exclude`

* Good, because exclusions stand apart.
* Bad, because it has the same meaning as `!`, and `!` is shorter and familiar from other tools, such as ripgrep.
