---
status: accepted
date: 2026-12-17
---

# Write the acceptance criteria in EARS and the statement in prose

## Context and Problem Statement

A requirement has a statement, and acceptance criteria apart from it, each with a name.
Specs and tests are linked to the criteria, never to the statement alone.
The statement says in a few lines what the system does and often why, such as "so that an ID is never declared again".
Acceptance criteria are written in [EARS](https://alistairmavin.com/ears/), as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
Which parts of a requirement are written in EARS?

## Decision Drivers

* The conditions and responses that specs and tests are compared with are written in the patterns.
* The statement keeps the purpose of the requirement.

## Considered Options

* The acceptance criteria only
* The statement only
* Both

## Decision Outcome

Chosen option: "The acceptance criteria only", because specs and tests are linked to the criteria, so that is where the patterns are compared with them, and because the statement keeps its purpose, which no pattern has a place for.
The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because the statement stays a short summary with its purpose.
* Bad, because the statement and the criteria are written in different forms, and review checks that they agree.

## Pros and Cons of the Options

### The acceptance criteria only

* Good, because the patterns are where links are made and checked.
* Good, because statements already read like a Ubiquitous pattern, "The system shall …", with their purpose added.

### The statement only

* Good, because each requirement has one sentence in a pattern.
* Bad, because nothing is linked to the statement, so the criteria that specs and tests are compared with stay free prose.

### Both

* Good, because the whole requirement has one form.
* Bad, because the purpose of the requirement needs a place outside the patterns.
