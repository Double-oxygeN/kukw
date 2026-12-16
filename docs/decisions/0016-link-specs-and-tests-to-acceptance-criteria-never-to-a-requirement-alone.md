---
status: accepted
date: 2026-12-16
---

# Link specs and tests to acceptance criteria, never to a requirement alone

## Context and Problem Statement

A link from a spec or a test can name a whole requirement or one of its acceptance criteria.
A link to a whole requirement does not say which part of it the spec formalizes or the test checks, so review compares a whole requirement with a formula or a test.
What do the links of specs and tests name?

## Decision Drivers

* Review compares one criterion, stated in one sentence, against the formula or the test that checks it.
* A check of coverage over the criteria covers the requirement.

## Considered Options

* Always a criterion
* A criterion, or the requirement for its statement

## Decision Outcome

Chosen option: "Always a criterion", because the criteria then cover the statement of the requirement, and each link names one claim.
The implementation keeps linking the requirement it serves.
The links are stated by `TRACE_001` and `TRACE_004`, and the criteria by `REQ_003`.

### Consequences

* Good, because each link of a spec or a test names one claim.
* Bad, because what a spec formalizes of the statement has to be stated as a criterion.

## Pros and Cons of the Options

### Always a criterion

* Good, because a coverage check over criteria covers the requirement.
* Bad, because every part of a statement that a spec formalizes needs a criterion.

### A criterion, or the requirement for its statement

* Good, because a spec can link a requirement without stating a criterion.
* Bad, because links to the whole requirement remain, and say no more than a link without criteria.
