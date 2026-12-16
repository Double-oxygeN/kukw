---
status: accepted
date: 2026-12-16
---

# Give the libraries of the formal base fixed names

## Context and Problem Statement

The formal base has a library of requirements and a library of specs.
Kukw reads them by the names of their root modules, and the module names of a build must be unique among its packages.
How are the libraries of the formal base named?

## Decision Drivers

* Kukw finds the requirements and specs of every project without a configuration.
* The names do not clash with the modules of the packages of a build.

## Considered Options

* `Requirements` and `Specs` in every project
* Names with the name of the project, such as `<Project>Requirements`

## Decision Outcome

Chosen option: "`Requirements` and `Specs` in every project", because Kukw then finds them in every project without a configuration.
The layout is described in [docs/formal-base.md](../formal-base.md#layout).

### Consequences

* Good, because every project has the same layout.
* Neutral, because the names must be unique among the packages of a build; no dependency of Kukw has modules of these names.

## Pros and Cons of the Options

### `Requirements` and `Specs` in every project

* Good, because Kukw finds them in every project by the same names.
* Bad, because the names must be unique among the packages of a build.

### Names with the name of the project, such as `<Project>Requirements`

* Good, because they are unique across packages.
* Bad, because Kukw has to be told the name of each project.
