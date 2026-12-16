---
status: accepted
date: 2026-12-16
---

# Record no origin in a requirement

## Context and Problem Statement

A clarified requirement holds its statement, its title, its decided formal level and its acceptance criteria.
It could also record where it came from, such as the Issue it was clarified from.
Does a requirement record its origin?

## Decision Drivers

* Each piece of information is recorded once, so that copies cannot drift apart.
* The format works for every target project, also one where an agent asks a developer directly and nothing else is recorded.
* Artifacts link to a requirement, not a requirement to its sources ([principle 5](../vision.md#traceability)).

## Considered Options

* No; the origin is found where the project tracks its requirements
* A field that records its origin, such as an Issue

## Decision Outcome

Chosen option: "No; the origin is found where the project tracks its requirements", because in some processes there is nothing to record, and the vision asks for links from the artifacts to a requirement, not from a requirement to its source.
The fields of a requirement are described in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a requirement does not depend on a tool of a particular project.
* Bad, because the origin of a requirement is found only where the project tracks it.

## Pros and Cons of the Options

### No; the origin is found where the project tracks its requirements

* Good, because the requirement holds only what it demands.
* Bad, because the reader looks elsewhere for the discussion behind a requirement.

### A field that records its origin, such as an Issue

* Good, because the discussion behind a requirement is one step away.
* Bad, because in some processes there is nothing to record, and a link from a requirement to its source goes against the direction of links of the vision.
