---
status: proposed
date: 2026-12-19
---

# Lower the reached verification level only of the criteria that a change touches

## Context and Problem Statement

When a requirement or its spec turns out to be wrong, the requirement goes back to clarification and is changed.
The formal level that the requirement had reached was set by the change to the level that its specs reach, and lowered at once when the spec does not match the requirement, as decided in 0029, "Set the formal level of a requirement that goes back by its change", which this record supersedes.
A requirement no longer has a level: each acceptance criterion has a verification level, decided during clarification, and reaches it on its own.
When a requirement goes back, which levels that its criteria have reached are lowered, and when?

## Decision Drivers

* A level that a criterion has reached stays true.
* A level is not lowered and raised again for a change that does not touch what verifies the criterion.

## Considered Options

* By the change, for the criteria that it touches, to the level that their specs and tests reach; at once, for the criteria that a spec formalizes when the spec does not match the requirement
* By the change, for every criterion of the requirement
* At once when the requirement goes back, for every criterion of the requirement

## Decision Outcome

Chosen option: "By the change, for the criteria that it touches, to the level that their specs and tests reach; at once, for the criteria that a spec formalizes when the spec does not match the requirement", because the level of each criterion is then set when it is known whether the change touches it, and a level that a wrong spec claimed is not shown in the meantime.
The way back is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because a change to one criterion keeps the levels that the others have reached.
* Good, because a level that a wrong spec claimed is lowered at once.
* Bad, because which criteria a change touches has to be decided for each change, which review checks.

## Pros and Cons of the Options

### By the change, for the criteria that it touches, to the level that their specs and tests reach; at once, for the criteria that a spec formalizes when the spec does not match the requirement

* Good, because the levels change only where the change does.
* Good, because a level that a wrong spec claimed is not shown in the meantime.

### By the change, for every criterion of the requirement

* Good, because nothing has to be decided about which criteria the change touches.
* Bad, because the criteria that the change does not touch are lowered and raised again.

### At once when the requirement goes back, for every criterion of the requirement

* Good, because no level ever overstates what holds.
* Bad, because every level is lowered and raised again, also when the change touches one criterion.
