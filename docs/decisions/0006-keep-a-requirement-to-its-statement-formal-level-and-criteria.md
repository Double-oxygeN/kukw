---
status: accepted
date: 2026-12-16
---

# Keep a requirement to its statement, formal level and criteria

## Context and Problem Statement

A clarified requirement could also record where it came from, its version, its status, the questions asked during its clarification, and the artifacts that serve it.
What does a clarified requirement hold?

## Decision Drivers

* Each piece of information is recorded once, so that copies cannot drift apart.
* A requirement explains itself and stays short. Questions asked during clarification are a means to make it precise, not part of it ([principle 6](../vision.md#6-questions-over-guesses)).
* The format works for every target project, also one where an agent asks a developer directly and nothing else is recorded.

## Considered Options

* Its statement, title, decided formal level and acceptance criteria only
* Also its origin, such as the Issue it was clarified from
* Also a version written by hand
* Also the questions and answers of its clarification, or a list of the decisions made during it

## Decision Outcome

Chosen option: "Its statement, title, decided formal level and acceptance criteria only", because everything else is either recorded elsewhere, can be computed, or is a means of clarification rather than part of the requirement.
The fields are described in [docs/formal-base.md](../formal-base.md#requirements).
Its status is tracked outside it, and the artifacts link to it, not the other way round ([principle 5](../vision.md#5-traceability)).

### Consequences

* Good, because a requirement is read on its own, and nothing in it has to be kept in step with something else.
* Good, because a change to a requirement can be found from its content and from the links to it, without a version kept by hand.
* Bad, because what was learned during clarification has to be written into the statement and the criteria, or it is lost.

## Pros and Cons of the Options

### Its statement, title, decided formal level and acceptance criteria only

* Good, because the requirement holds only what it demands.
* Bad, because the reader looks elsewhere for its history.

### Also its origin, such as the Issue it was clarified from

* Good, because the discussion behind a requirement is one step away.
* Bad, because in some processes there is nothing to record, and the vision asks for links from the artifacts to a requirement, not from a requirement to its source.

### Also a version written by hand

* Good, because a change is visible in the declaration.
* Bad, because versions can be told apart from the content of the declaration itself.

### Also the questions and answers of its clarification, or a list of the decisions made during it

* Good, because the reasons for each criterion are kept.
* Bad, because too much recorded information makes implementations worse, and the requirement no longer explains itself.
