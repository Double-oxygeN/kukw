---
status: accepted
date: 2026-12-24
---

# Record the cases left out on purpose where the status of a requirement is tracked

## Context and Problem Statement

Clarification goes through a list of cases outside normal use (0091, "Go through a list of cases outside normal use during clarification"), and the owner of a requirement may decide that no criterion states a case.
0053, "Write what clarification learns into the requirement, not its questions", keeps only the statement and the criteria in the requirement, and these do not show a case that is left out.
Where is a case that is left out on purpose recorded?
This was asked in [#122](https://github.com/Double-oxygeN/kukw/issues/122).

## Decision Drivers

* Validation and later readers can tell a case that was left out on purpose from one that nobody thought of.
* A requirement explains itself and stays short.

## Considered Options

* Where the project tracks the status of its requirements
* In the declaration of the requirement
* Nowhere

## Decision Outcome

Chosen option: "Where the project tracks the status of its requirements", because the record is found when the requirement is validated or clarified again, and the requirement still holds only what the system does.
This is described in [docs/clarification.md](../clarification.md#outcome-of-a-case).

### Consequences

* Good, because the same case is not discussed again without its reason.
* Good, because the requirement does not change its form.
* Bad, because a reader of the requirement alone does not see what was left out.
* Neutral, because the record is natural-language text that Kukw does not check, like the list of the accepted decisions that a requirement touches.

## Pros and Cons of the Options

### Where the project tracks the status of its requirements

* Good, because the result of validation is recorded in the same place.
* Bad, because the record is apart from the requirement, and can be forgotten when the requirement changes.

### In the declaration of the requirement

* Good, because the requirement and what it leaves out are read together.
* Bad, because it changes 0053 and the form of a requirement, which holds nothing but its statement, its title and its criteria.

### Nowhere

* Good, because nothing more is written.
* Bad, because a case that was left out on purpose looks like one that was missed, and is reported and discussed again.
