---
status: accepted
date: 2026-12-16
---

# Keep the stage while the cause of a finding is unknown, unless a criterion fails

## Context and Problem Statement

A finding sends a requirement back as far as its cause, but the cause is not always known when the finding is made.
What is the stage of a requirement while the cause of a finding is not known?

## Decision Drivers

* A stage that a requirement has reached stays true: a validated requirement meets every one of its acceptance criteria in the running system.
* A requirement whose criteria all hold does not go back on a suspicion.

## Considered Options

* Back to "implemented" if a criterion does not hold, otherwise unchanged, until the cause is known
* Unchanged until the cause is known
* Back to "implemented" until the cause is known

## Decision Outcome

Chosen option: "Back to 'implemented' if a criterion does not hold, otherwise unchanged, until the cause is known", because "validated" then stays true whatever the cause turns out to be, and a requirement whose criteria all hold does not go back on a suspicion.
The way back is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because the stage stays true while the cause is looked for.
* Neutral, because the stage may change again when the cause is known.

## Pros and Cons of the Options

### Back to "implemented" if a criterion does not hold, otherwise unchanged, until the cause is known

* Good, because "validated" stays true, and a requirement whose criteria all hold does not go back on a suspicion.
* Neutral, because the stage may change again when the cause is known.

### Unchanged until the cause is known

* Bad, because a validated requirement may have a criterion that does not hold while the cause is looked for.

### Back to "implemented" until the cause is known

* Bad, because a requirement whose criteria all hold goes back for an observation that may not concern it.
