---
status: accepted
date: 2026-12-16
---

# Keep no version in a requirement

## Context and Problem Statement

A requirement changes when it is clarified again, and artifacts that were checked against it may then be stale.
Does a requirement hold a version?

## Decision Drivers

* Each piece of information is recorded once, so that copies cannot drift apart.
* A change to a requirement can be found.

## Considered Options

* No; a change is found from the content of the declaration and the links to it
* A version written by hand

## Decision Outcome

Chosen option: "No; a change is found from the content of the declaration and the links to it", because versions can be told apart from the content of the declaration itself, and tracking changes depends on how the links are written.
The fields of a requirement are described in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a version cannot be forgotten or drift from the content.
* Bad, because Kukw has to compare content to tell versions apart.

## Pros and Cons of the Options

### No; a change is found from the content of the declaration and the links to it

* Good, because nothing has to be kept in step by hand.
* Bad, because finding the artifacts that a change makes stale depends on how links are written.

### A version written by hand

* Good, because a change is visible in the declaration.
* Bad, because it can be forgotten, and versions can be told apart from the content of the declaration itself.
