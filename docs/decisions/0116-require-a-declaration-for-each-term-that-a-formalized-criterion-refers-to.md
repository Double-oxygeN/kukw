---
status: accepted
date: 2026-12-29
---

# Require a declaration for each term that a formalized criterion refers to

## Context and Problem Statement

0112, "Represent a term by a declaration of any kind but a claim", has a spec link a declaration to a term, but does not require that a term has one.
0100, "Require a type for each term that a formalized criterion refers to", required a type of the terms that a criterion at `modelChecked` or `proved` refers to in its own text.
A term that names an action or a component of the state can now have a declaration too.
Which terms need a declaration, and how does Kukw know them?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* What a formalized criterion speaks of is formalized as well.
* A missing declaration is found by a machine, and nobody has to remember to ask for it.
* Terms can come up step by step, and a term that no spec has to treat needs no declaration.

## Considered Options

* The terms that a criterion at `modelChecked` or `proved` refers to in its own text
* These terms, and those that their definitions refer to
* The terms that have a mark in the glossary
* Every term

## Decision Outcome

Chosen option: "The terms that a criterion at `modelChecked` or `proved` refers to in its own text", because the levels and the references already say which terms a proposition has to speak of.

- A term has no mark, neither to ask for a declaration nor to be left out. When the level of a criterion changes, the terms that need one change with it.
- There is no exception for what happens outside the system. Such a criterion names what the system learns, such as a report or a time-out, and what depends on the environment gets a criterion of its own at `tested` or `untested`.
- `kukw check-links` reports a term without a declaration that it needs, because the requirements are built before the specs. `kukw show-requirements` shows it as a missing link.

The rules are stated by `TRACE_007` and `VIEW_001`, and described in [docs/formal-base.md](../formal-base.md#glossary).
This record supersedes 0100.

### Consequences

* Good, because a criterion does not count as formalized while a term in it has no formal representation.
* Good, because nothing has to be kept up to date by hand.
* Bad, because a criterion cannot be decided at these levels while one of its terms has no declaration, without an exception.

## Pros and Cons of the Options

### The terms that a criterion at `modelChecked` or `proved` refers to in its own text

* Good, because it follows from what is recorded already.
* Bad, because a term that only a definition refers to may lack a declaration that would help to read the specs.

### These terms, and those that their definitions refer to

* Good, because everything that the criterion rests on is formalized.
* Bad, because a declaration can represent a term without one for each word of its definition.

### The terms that have a mark in the glossary

* Good, because the glossary shows which terms are formalized, or why one is not, such as one for an event outside the system.
* Bad, because the mark can be forgotten, or disagree with the levels of the criteria.

### Every term

* Good, because the rule is the simplest.
* Bad, because terms of criteria that only tests check would need a spec that nothing uses.
