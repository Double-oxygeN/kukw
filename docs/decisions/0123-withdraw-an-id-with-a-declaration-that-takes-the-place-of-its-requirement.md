---
status: accepted
date: 2026-12-31
---

# Withdraw an ID with a declaration that takes the place of its requirement

## Context and Problem Statement

An ID is never changed or reused.
A requirement may turn out to be wrong or no longer needed after it is declared.
Kukw sees only what is declared now, so if a requirement is simply deleted, nothing records that its ID was used, and the next requirement of its area can get the same ID.

0011, "Withdraw a requirement with a declaration that keeps its ID", had a declaration take the place of the requirement, and called the requirement withdrawn.
But a requirement is what is declared as one, and after the withdrawal there is none: only its ID and the reason are left.
An ID with which no requirement was ever declared can be withdrawn too.
What is withdrawn, and how is it recorded, so that the ID is never declared again?
This was asked in [#160](https://github.com/Double-oxygeN/kukw/issues/160).

## Decision Drivers

* An ID that was used is never declared again, and Kukw can tell the next ID of an area from the declarations alone.
* The content of a requirement that is no longer wanted does not stay among the requirements, so that nothing is linked to it or mistaken for a requirement.
* The word "requirement" has one meaning.
* Lean and the commands of Kukw reject a mistake when the requirements are built, as they do for requirements.
* The record works for every target project, without a particular issue tracker or version control system.

## Considered Options

* A declaration that withdraws the ID, in place of the requirement
* A declaration that withdraws the requirement, and keeps its ID
* A field of the requirement that marks it as withdrawn
* The highest number used, recorded in the declaration of the area
* Deleting the requirement, with its history kept by version control

## Decision Outcome

Chosen option: "A declaration that withdraws the ID, in place of the requirement", because it removes the content of the requirement, records the ID where Lean and Kukw see it, and says of the ID what holds of it.

- The command is `withdrawn_id`. It replaces `withdrawn_requirement`.
- "Withdrawn" is a term of its own, said of an ID, as "in use" is.
- The withdrawal is stated by `REQ_002`, and the next ID of an area counts withdrawn IDs, as `REQ_001` states.

This record supersedes 0011.

### Consequences

* Good, because an ID that was used cannot be declared again, and the next ID counts it.
* Good, because the reason for a withdrawal is recorded with it.
* Good, because "requirement" does not have to be told apart into those that are declared and those that are withdrawn.
* Bad, because a formal base that uses `withdrawn_requirement` has to be changed.
* Bad, because removing a withdrawal, or removing a requirement without withdrawing its ID, is not detected; review checks both.

## Pros and Cons of the Options

### A declaration that withdraws the ID, in place of the requirement

* Good, because the ID is recorded where Lean and Kukw see it, and the content is removed.
* Good, because an ID that no requirement ever had is withdrawn in the same way, without speaking of a requirement.
* Bad, because removing the withdrawal itself is not detected.

### A declaration that withdraws the requirement, and keeps its ID

* Good, because people say that a requirement is withdrawn.
* Bad, because it speaks of a requirement that is not there, and gives the word a second meaning.

### A field of the requirement that marks it as withdrawn

* Good, because nothing new has to be declared.
* Bad, because the content of the requirement stays among the requirements, and every reader of requirements has to skip it.

### The highest number used, recorded in the declaration of the area

* Good, because the area alone tells the next number.
* Bad, because the number has to be updated by hand for every requirement, and the record does not say which IDs were withdrawn or why.

### Deleting the requirement, with its history kept by version control

* Good, because nothing stays in the modules.
* Bad, because Kukw does not see the history, so it cannot reject an ID that was used or count it for the next ID.
