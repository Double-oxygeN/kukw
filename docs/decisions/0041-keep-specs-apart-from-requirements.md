---
status: accepted
date: 2026-12-16
---

# Keep specs apart from requirements

## Context and Problem Statement

A spec imports Veil and the requirements whose criteria it formalizes.
Requirements are read by every project, also by one that formalizes none of them.
Are specs kept in the library of the requirements?

## Decision Drivers

* Requirements are built without Veil.
* A model that serves requirements of several areas has a natural place.

## Considered Options

* In the library `Specs`, apart from `Requirements`
* Next to their requirements, in `Requirements`

## Decision Outcome

Chosen option: "In the library `Specs`, apart from `Requirements`", because requirements are then built without Veil, and a model that serves several areas has its own place.
The libraries and their imports are described in [docs/formal-base.md](../formal-base.md#imports).

### Consequences

* Good, because requirements are built without building Veil.
* Bad, because a reader goes from a requirement to its spec through the links of the spec.

## Pros and Cons of the Options

### In the library `Specs`, apart from `Requirements`

* Good, because `Requirements` does not depend on Veil.
* Bad, because a spec and its requirements are in different files.

### Next to their requirements, in `Requirements`

* Good, because a requirement and its spec are read together.
* Bad, because `Requirements` would then depend on Veil, and a model that serves requirements of several areas would have no natural place.
