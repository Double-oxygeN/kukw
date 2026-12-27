---
status: accepted
date: 2026-12-27
---

# Require a type for each term that a formalized criterion refers to

## Context and Problem Statement

0098, "Link claims to criteria and types to terms, never to a requirement alone", has a spec link a type to a term, but does not require that a term has one.
Some terms are treated by code alone, such as those of criteria that only tests check.
A criterion at `modelChecked` or `proved` is formalized, and its proposition has to speak of what its terms name.
In the requirements that were looked at, 77 of 177 criteria were at these levels, and one term that three of them refer to had no declaration in a spec, which nothing reported.
Which terms need a type, and how does Kukw know them?
This was asked in [#137](https://github.com/Double-oxygeN/kukw/issues/137).

## Decision Drivers

* What a formalized criterion speaks of is formalized as well.
* A missing type is found by a machine, and nobody has to remember to ask for it.
* A term that no spec has to treat needs no type.

## Considered Options

* The terms that a criterion at `modelChecked` or `proved` refers to in its own text
* These terms, and those that their definitions refer to
* The terms that have a mark in the glossary
* Every term

## Decision Outcome

Chosen option: "The terms that a criterion at `modelChecked` or `proved` refers to in its own text", because the levels and the references already say which terms a proposition has to speak of.

- A term has no mark, neither to ask for a type nor to be left out. When the level of a criterion changes, the terms that need a type change with it.
- `kukw check-links` reports a term without a type that it needs, because the requirements are built before the specs. `kukw show-requirements` shows it as a missing link.

The rules are stated by `TRACE_007` and `VIEW_001`, and described in [docs/formal-base.md](../formal-base.md#glossary).

### Consequences

* Good, because a criterion does not count as formalized while a term in it has no formal representation.
* Good, because nothing has to be kept up to date by hand.
* Bad, because a criterion cannot be decided at these levels while one of its terms has no type, without an exception.
* Bad, because Kukw does not check that the proposition of the criterion uses the type. Review does.

## Pros and Cons of the Options

### The terms that a criterion at `modelChecked` or `proved` refers to in its own text

* Good, because it follows from what is recorded already.
* Bad, because a term that only a definition refers to may lack a type that would help to read the specs.

### These terms, and those that their definitions refer to

* Good, because everything that the criterion rests on is formalized.
* Bad, because a type can represent a term without a type for each word of its definition.

### The terms that have a mark in the glossary

* Good, because the glossary shows which terms are formalized, or why one is not.
* Bad, because the mark can be forgotten, or disagree with the levels of the criteria.

### Every term

* Good, because the rule is the simplest.
* Bad, because terms of criteria that only tests check would need a spec that nothing uses.
