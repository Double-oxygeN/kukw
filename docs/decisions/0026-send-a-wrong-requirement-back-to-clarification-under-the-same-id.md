---
status: accepted
date: 2026-12-16
---

# Send a wrong requirement back to clarification under the same ID

## Context and Problem Statement

Validation is the last step of the [Kukw cycle](../vision.md#the-kukw-cycle): a requirement reaches the stage "validated" when its behavior is confirmed in the running system.
Kukw's first requirements were validated by hand. For `REQ_001`, every acceptance criterion held, and the requirement was still not accepted: one criterion contradicted an accepted decision on where the commands run, and the mismatch had passed clarification, the spec, the implementation and their reviews unnoticed.
How does a requirement go back when the requirement itself is wrong or incomplete, also after it was validated?

## Decision Drivers

* A finding goes back as far as its cause, and no further.
* An ID is never changed or reused, and a requirement that is no longer wanted is withdrawn.

## Considered Options

* Back to clarification under the same ID
* Always a new requirement with a new ID, and the validated requirement stays as it is

## Decision Outcome

Chosen option: "Back to clarification under the same ID", because the ID that specs, implementation and tests link to stays, and the history of the requirement stays in one place.
The way back is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because a correction keeps the links to the requirement, and clarification may still split off a separate behavior as a new requirement, or withdraw it.
* Bad, because a requirement that was done can go back, so "done" is not final.

## Pros and Cons of the Options

### Back to clarification under the same ID

* Good, because the ID that specs, implementation and tests link to stays, and the history of the requirement stays in one place.
* Bad, because a requirement that was done is reopened.

### Always a new requirement with a new ID, and the validated requirement stays as it is

* Good, because a validated requirement is never changed.
* Bad, because a correction of one criterion needs a new requirement and the withdrawal or the coexistence of the old one, and links move to a new ID.
