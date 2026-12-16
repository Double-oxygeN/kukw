---
status: accepted
date: 2026-12-16
---

# Validate a requirement against its intent and the accepted decisions it touches

## Context and Problem Statement

Validation is the last step of the [Kukw cycle](../vision.md#the-kukw-cycle): a requirement reaches the stage "validated" when its behavior is confirmed in the running system.
Kukw's first requirements were validated by hand. For `REQ_001`, every acceptance criterion held, and the requirement was still not accepted: one criterion contradicted an accepted decision on where the commands run, and the mismatch had passed clarification, the spec, the implementation and their reviews unnoticed.
What does validation check?

## Decision Drivers

* Validation finds what the earlier steps cannot find: a requirement whose criteria all hold and that is still not what was intended.
* The rules work for every target project.

## Considered Options

* The acceptance criteria in the running system, and the requirement against its intent and the accepted decisions it touches
* The acceptance criteria in the running system only

## Decision Outcome

Chosen option: "The acceptance criteria in the running system, and the requirement against its intent and the accepted decisions it touches", because it checks what no model check, proof or test checks.
Validation is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because a requirement whose criteria all hold and that is not what was intended is found before it counts as done.
* Bad, because validation takes time, and the judgment of the intent cannot be made by a machine.

## Pros and Cons of the Options

### The acceptance criteria in the running system, and the requirement against its intent and the accepted decisions it touches

* Good, because it finds a requirement whose criteria all hold and that is still not what was intended, as `REQ_001` was.
* Bad, because a judgment of the intent cannot be made by a machine.

### The acceptance criteria in the running system only

* Good, because the check is mechanical and could be automated.
* Bad, because it repeats what the tests already check, and would have accepted `REQ_001` as it was.
