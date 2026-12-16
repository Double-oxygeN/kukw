---
status: accepted
date: 2026-12-16
---

# Let the owner of a requirement decide its validation

## Context and Problem Statement

Validation checks each acceptance criterion of a requirement in the running system, and the requirement against its intent and the accepted decisions it touches.
Running the criteria is mechanical; judging the intent is not.
Who decides the result of validation?

## Decision Drivers

* Humans own the requirements and approve the decisions; agents assist ([principle 7](../vision.md#7-humans-decide-agents-assist)).
* The owner spends time on the judgment, not on what an agent can do.

## Considered Options

* An agent may run the checks and draft the record; the owner of the requirement decides
* The owner of the requirement does all of it
* An agent decides when every criterion holds

## Decision Outcome

Chosen option: "An agent may run the checks and draft the record; the owner of the requirement decides", because the mechanical part is done by an agent, and the judgment of the intent stays with the owner.
Validation is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because the owner judges the intent without running each criterion by hand.
* Bad, because a requirement waits for its owner to be validated.

## Pros and Cons of the Options

### An agent may run the checks and draft the record; the owner of the requirement decides

* Good, because the mechanical part is done by an agent, and the judgment of the intent stays with the owner.

### The owner of the requirement does all of it

* Good, because nothing is delegated.
* Bad, because the owner spends time on running each criterion by hand.

### An agent decides when every criterion holds

* Bad, because the intent is the owner's, and an agent that accepts every requirement whose criteria hold would have accepted `REQ_001`.
