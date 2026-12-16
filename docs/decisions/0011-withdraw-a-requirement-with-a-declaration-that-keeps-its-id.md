---
status: accepted
date: 2026-12-16
---

# Withdraw a requirement with a declaration that keeps its ID

## Context and Problem Statement

An ID is never changed or reused.
A requirement may turn out to be wrong or no longer needed after it is clarified.
Kukw sees only the requirements that are declared now, so if a requirement is simply deleted, nothing records that its ID was used, and the next requirement of its area can get the same ID.
How is a clarified requirement withdrawn, so that its ID is never declared again?

## Decision Drivers

* An ID that was used is never declared again, and Kukw can tell the next ID of an area from the declarations alone.
* The content of a withdrawn requirement does not stay among the requirements, so that nothing is linked to it or mistaken for a requirement.
* Lean and the commands of Kukw reject a mistake when the requirements are built, as they do for requirements.
* The record works for every target project, without a particular issue tracker or version control system.

## Considered Options

* A withdrawal declaration that replaces the requirement
* A field of the requirement that marks it as withdrawn
* The highest number used, recorded in the declaration of the area
* Deleting the requirement, with its history kept by version control

## Decision Outcome

Chosen option: "A withdrawal declaration that replaces the requirement", because it removes the content of the requirement and still records its ID where Lean and Kukw see it.
The withdrawal is stated by `REQ_002`, and the next ID of an area counts withdrawn IDs, as `REQ_001` states.

### Consequences

* Good, because an ID that was used cannot be declared again, and the next ID counts it.
* Good, because the reason for a withdrawal is recorded with it.
* Bad, because removing a withdrawal, or moving a requirement out of its module other than by withdrawing it, is not detected; review checks both.

## Pros and Cons of the Options

### A withdrawal declaration that replaces the requirement

* Good, because the ID is recorded where Lean and Kukw see it, and the content is removed.
* Bad, because removing the withdrawal itself is not detected.

### A field of the requirement that marks it as withdrawn

* Good, because nothing new has to be declared.
* Bad, because the content of the withdrawn requirement stays among the requirements, and every reader of requirements has to skip it.

### The highest number used, recorded in the declaration of the area

* Good, because the area alone tells the next number.
* Bad, because the number has to be updated by hand for every requirement, and the record does not say which IDs were withdrawn or why.

### Deleting the requirement, with its history kept by version control

* Good, because nothing stays in the modules.
* Bad, because Kukw does not see the history, so it cannot reject an ID that was used or count it for the next ID.
