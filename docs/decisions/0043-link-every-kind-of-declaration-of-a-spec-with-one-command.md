---
status: accepted
date: 2026-12-16
---

# Link every kind of declaration of a spec with one command

## Context and Problem Statement

A spec links to the acceptance criteria that it formalizes with a command.
It may link properties of a Veil model, theorems proved by hand, and other declarations, while model checks and proofs are commands that cover the properties of the whole model, not declarations of their own.
Are there separate commands for properties, model checks and proofs?

## Decision Drivers

* A spec has one form of link.
* Model checks and proofs are linked through what they check.

## Considered Options

* One command, `formalizes`, for every kind of declaration
* Separate commands for properties, model checks and proofs

## Decision Outcome

Chosen option: "One command, `formalizes`, for every kind of declaration", because model checks and proofs cover the properties of the whole model, so they are linked through the properties they check.
The command is stated by `TRACE_001`.

### Consequences

* Good, because a spec has one form of link.
* Neutral, because Kukw tells properties and theorems apart by what they are, as `TRACE_002` states.

## Pros and Cons of the Options

### One command, `formalizes`, for every kind of declaration

* Good, because a spec has one form of link, and model checks and proofs are linked through the properties they check.
* Bad, because what a link means depends on what it names.

### Separate commands for properties, model checks and proofs

* Good, because each kind of link is explicit.
* Bad, because model checks and proofs are not declarations of their own, so there is nothing for such a link to name.
