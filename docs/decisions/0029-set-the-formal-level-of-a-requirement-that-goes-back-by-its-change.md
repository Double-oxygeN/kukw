---
status: accepted
date: 2026-12-16
---

# Set the formal level of a requirement that goes back by its change

## Context and Problem Statement

When a requirement or its spec turns out to be wrong, the requirement goes back to clarification and is changed.
The formal level that the requirement has reached may no longer hold for the changed requirement, or, when the spec does not match the requirement, it did not hold in the first place.
When is the formal level of a requirement that goes back lowered?

## Decision Drivers

* A formal level that a requirement has reached stays true.
* The level is not lowered and raised again for a change that does not touch what the specs formalize.

## Considered Options

* By the change to the requirement or the spec, to the level that the specs reach; at once when the spec does not match the requirement
* Only by the change to the requirement or the spec
* At once when the requirement goes back, until the change shows that the specs still reach the level

## Decision Outcome

Chosen option: "By the change to the requirement or the spec, to the level that the specs reach; at once when the spec does not match the requirement", because the level is then set when it is known which criteria the change touches, and a level that a wrong spec claimed is not shown in the meantime.
The way back is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because a change that does not touch what the specs formalize keeps the level.
* Good, because a level that a wrong spec claimed is lowered at once.
* Bad, because the level of a requirement that went back for another cause still shows what the specs reached before the change.

## Pros and Cons of the Options

### By the change to the requirement or the spec, to the level that the specs reach; at once when the spec does not match the requirement

* Good, because the level is set when it is known which criteria the change touches.
* Good, because a level that a wrong spec claimed is not shown in the meantime.

### Only by the change to the requirement or the spec

* Good, because the level changes once.
* Bad, because a spec that does not match the requirement keeps showing a level that does not hold.

### At once when the requirement goes back, until the change shows that the specs still reach the level

* Good, because the level never overstates what holds.
* Bad, because the level is lowered and raised again when the change does not touch the specs, which is not known when the requirement goes back.
