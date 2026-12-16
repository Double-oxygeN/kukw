---
status: accepted
date: 2026-12-16
---

# Declare the requirements of one area in one module

## Context and Problem Statement

Each requirement belongs to a requirement area, whose prefix starts its ID.
The requirements of a project are Lean declarations in the library `Requirements` of its formal base.
How are the requirements of a project split into modules?

## Decision Drivers

* The requirements of an area can be read together.
* A requirement is found from its ID.

## Considered Options

* One module for each area
* One module for each requirement

## Decision Outcome

Chosen option: "One module for each area", because the requirements of an area can then be read together, and the ID of a requirement tells its module.
The layout is described in [docs/formal-base.md](../formal-base.md#layout).

### Consequences

* Good, because a reader of an area sees all of its requirements.
* Bad, because changes that add requirements to the same area may conflict; two changes that take the same number usually show up as such a conflict.

## Pros and Cons of the Options

### One module for each area

* Good, because the requirements of an area are read together, and the ID tells the module.
* Bad, because changes that add requirements to the same area edit the same file and may conflict.

### One module for each requirement

* Good, because changes to different requirements never touch the same file.
* Bad, because the requirements of an area are spread over many files.
