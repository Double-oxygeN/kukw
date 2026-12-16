---
status: accepted
date: 2026-12-16
---

# List the accepted decisions that a requirement touches during clarification

## Context and Problem Statement

Validation is the last step of the [Kukw cycle](../vision.md#the-kukw-cycle): a requirement reaches the stage "validated" when its behavior is confirmed in the running system.
Kukw's first requirements were validated by hand. For `REQ_001`, every acceptance criterion held, and the requirement was still not accepted: one criterion contradicted an accepted decision on where the commands run, and the mismatch had passed clarification, the spec, the implementation and their reviews unnoticed.
Does clarification check the acceptance criteria against the accepted decisions that the requirement touches?

## Decision Drivers

* A mismatch with an accepted decision is found before the spec is written, when a change costs least.
* Validation and review can see what the requirement was checked against.

## Considered Options

* Check them, and list the decisions with the requirement
* Check them, without a list
* No check during clarification

## Decision Outcome

Chosen option: "Check them, and list the decisions with the requirement", because the check is then made before the spec, and the list tells validation and review what to check against.
The cycle in [docs/vision.md](../vision.md#the-kukw-cycle) states this.

### Consequences

* Good, because a mismatch with an accepted decision is looked for before the spec is written and again when the requirement is validated.
* Neutral, because the list is natural-language text that Kukw does not check.

## Pros and Cons of the Options

### Check them, and list the decisions with the requirement

* Good, because the check is made before the spec, when a change costs least, and the list tells validation and review what to check against.
* Bad, because the list is written by hand and can be incomplete.

### Check them, without a list

* Good, because nothing more is written.
* Bad, because validation and review cannot see which decisions were checked.

### No check during clarification

* Bad, because a mismatch is found only at validation, after the spec, the proofs and the implementation, as for `REQ_001`.
