---
status: accepted
date: 2026-12-16
---

# Send a requirement back to "implemented" when a criterion does not hold

## Context and Problem Statement

A finding, from validation or later, may show that an acceptance criterion of a requirement does not hold because the implementation or the tests are wrong.
What is the stage of the requirement until they are fixed?

## Decision Drivers

* A stage that a requirement has reached stays true: a validated requirement meets every one of its acceptance criteria in the running system.

## Considered Options

* Back to "implemented" until it is fixed and validated again
* Unchanged; the defect is tracked on its own

## Decision Outcome

Chosen option: "Back to 'implemented' until it is fixed and validated again", because "validated" then stays true: every criterion of a validated requirement holds.
The way back is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because the stage shows how far back a finding sent the requirement.
* Bad, because the stage changes more often.

## Pros and Cons of the Options

### Back to "implemented" until it is fixed and validated again

* Good, because "validated" stays true.
* Bad, because the stage changes more often.

### Unchanged; the defect is tracked on its own

* Good, because the stage changes less often.
* Bad, because a validated requirement may have a criterion that does not hold, and the stage does not show it.
