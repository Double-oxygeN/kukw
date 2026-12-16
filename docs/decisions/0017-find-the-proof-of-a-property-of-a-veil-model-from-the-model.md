---
status: accepted
date: 2026-12-16
---

# Find the proof of a property of a Veil model from the model

## Context and Problem Statement

A requirement whose decided formal level is "proved" needs complete proofs, and Kukw has to know which declarations are its proofs.
Veil adds the proofs of the verification conditions of a model to the environment as theorems only with `#gen_theorems`, and each of them assumes all properties and invariants of the model.
Linking a requirement to these theorems by hand meant linking it to every one of them, 70 names for each of two requirements, and the theorems of the `doesNotThrow` conditions were left out unnoticed.
How is the proof of a requirement to be proved found?

## Decision Drivers

* What a machine can decide, such as which theorems prove a property of a Veil model, is not written by hand.
* The links name what formalizes a criterion, so that review can compare them.
* The check fails when a requirement to be proved has no complete proof, not only when a proof contains a `sorry`.

## Considered Options

* The spec links the properties of a Veil model, and Kukw finds their proof from what Veil records
* The spec lists the theorems that prove a requirement by hand
* The spec links any declaration, and Kukw guesses its proof from the theorems that mention it

## Decision Outcome

Chosen option: "The spec links the properties of a Veil model, and Kukw finds their proof from what Veil records", because no verification condition is then left out, and the links name a few properties instead of every theorem.
A theorem proved by hand is linked with the proposition it proves.
The proofs are stated by `TRACE_002`, and their check by `CHECK_001`.

### Consequences

* Good, because the proof of a property is found by Kukw, so no verification condition is left out.
* Bad, because a property is linked only inside its model, after `#gen_theorems`, since what Veil records can be read only while elaborating.
* Bad, because the proof of a property depends on how Veil records its verification conditions, which may change with Veil.

## Pros and Cons of the Options

### The spec links the properties of a Veil model, and Kukw finds their proof from what Veil records

* Good, because no theorem is listed by hand, and none is left out.
* Bad, because Kukw depends on what Veil records about the verification conditions of a model.

### The spec lists the theorems that prove a requirement by hand

* Good, because nothing is guessed and nothing depends on Veil.
* Bad, because a requirement is linked to every theorem of its model, which says nothing about the criteria, and whether the list is complete is checked in review.

### The spec links any declaration, and Kukw guesses its proof from the theorems that mention it

* Good, because the links can name properties and actions alike.
* Bad, because a definition whose value is a proposition, or an action, has equation lemmas that mention it whether or not anything is proved, so a link to it passes without a proof.
