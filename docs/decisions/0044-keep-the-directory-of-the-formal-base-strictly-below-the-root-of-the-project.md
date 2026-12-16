---
status: accepted
date: 2026-12-16
---

# Keep the directory of the formal base strictly below the root of the project

## Context and Problem Statement

A project sets the directory of its formal base with `formalDir` in `kukw.config.toml`.
Several repositories could share one formal base outside their roots, and the root itself could hold the formal base.
Which directories can `formalDir` name?

## Decision Drivers

* The project carries all of its formal base with it.
* The formal base stays apart from the implementation, so that the implementation does not depend on it.

## Considered Options

* Only directories strictly below the root of the project
* Any directory

## Decision Outcome

Chosen option: "Only directories strictly below the root of the project", because the formal base is then carried with the project and stays apart from its implementation.
The allowed paths are stated by `PROJ_001`.

### Consequences

* Good, because the spec of the setting proves that the directory is strictly below the root.
* Bad, because a project cannot keep its formal base outside its root.

## Pros and Cons of the Options

### Only directories strictly below the root of the project

* Good, because the formal base is carried with the project, and cannot be the package of the implementation of a project written in Lean.
* Bad, because several repositories cannot share one formal base.

### Any directory

* Good, because several repositories could share one formal base.
* Bad, because the formal base would then not be carried with the project, and the root itself would merge the formal base with the implementation of a project written in Lean.
