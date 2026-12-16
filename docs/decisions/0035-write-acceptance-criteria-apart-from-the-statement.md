---
status: accepted
date: 2026-12-16
---

# Write acceptance criteria apart from the statement

## Context and Problem Statement

A requirement has a statement, and acceptance criteria that say when it is met.
Tests and specs are matched against the individual criteria.
Where are the acceptance criteria of a requirement written?

## Decision Drivers

* A test or a spec can be matched against one criterion.
* The statement stays short.

## Considered Options

* A section of their own, apart from the statement
* Inside the statement

## Decision Outcome

Chosen option: "A section of their own, apart from the statement", because tests and specs can then be matched against the individual criteria.
The section `acceptance` is stated by `REQ_003`.

### Consequences

* Good, because each criterion can be named and linked.
* Bad, because what the statement says and what the criteria say can drift apart, which review checks.

## Pros and Cons of the Options

### A section of their own, apart from the statement

* Good, because each criterion can be referenced and linked on its own.
* Bad, because the requirement has two parts to read.

### Inside the statement

* Good, because the requirement is one text.
* Bad, because a criterion cannot be told apart from the rest of the text, so nothing can link to it.
