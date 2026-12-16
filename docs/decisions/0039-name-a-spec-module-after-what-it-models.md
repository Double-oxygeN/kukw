---
status: accepted
date: 2026-12-16
---

# Name a spec module after what it models

## Context and Problem Statement

A spec module holds one Veil model, or the Lean definitions of one part of the system, and may formalize the criteria of requirements of several areas.
How is a spec module named?

## Decision Drivers

* A spec is found from what it models.
* A spec that serves several areas has one natural place.

## Considered Options

* After what it models, such as `Specs/RequirementRegistry.lean`
* After the requirement area, such as `Specs/<Area>/…`

## Decision Outcome

Chosen option: "After what it models, such as `Specs/RequirementRegistry.lean`", because one model may serve requirements of several areas.
The specs are described in [docs/formal-base.md](../formal-base.md#specs).

### Consequences

* Good, because a model is not split or copied along areas.
* Neutral, because the specs of a requirement are found from the links to its criteria.

## Pros and Cons of the Options

### After what it models, such as `Specs/RequirementRegistry.lean`

* Good, because a spec that serves several areas has one natural place.
* Bad, because a spec is not found from the area of a requirement; the links of the spec are followed instead.

### After the requirement area, such as `Specs/<Area>/…`

* Good, because specs are found the same way as requirements.
* Bad, because one model may serve requirements of several areas, and the area would then need a rule of its own.
