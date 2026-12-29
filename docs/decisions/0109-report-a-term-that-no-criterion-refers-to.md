---
status: accepted
date: 2026-12-29
---

# Report a term that no criterion refers to

## Context and Problem Statement

0097, "Require an implementation and a reference for every term", has Kukw report a term that no implementation is linked to, and a term that no criterion refers to.
With 0107, "Let the implementation name only the declarations that it follows", no comment names a term, so the first is found only through the type that a spec links to the term.
Some terms have none, such as those of criteria that only tests check.
Which terms does Kukw report?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* What no longer serves a requirement does not stay in the glossary.
* A word whose meaning has to be agreed on can be a term, also when nothing in the specs or the code represents it.
* A type of the specs that no code follows is found by a machine.

## Considered Options

* A term that no criterion refers to, and a type linked to a term that no code follows
* These, and a term without a type
* Neither

## Decision Outcome

Chosen option: "A term that no criterion refers to, and a type linked to a term that no code follows", because a term is a word that the glossary defines, and what represents it is asked for only where a claim is formalized.

- A term that a criterion at `modelChecked` or `proved` refers to needs a declaration, as decided in 0116, "Require a declaration for each term that a formalized criterion refers to".
- Several pieces of code that follow one type are no error. They are a sign to consider whether they should share code.

The rules are stated by `TRACE_007`, and what a link to a term shows is described in [docs/formal-base.md](../formal-base.md#links-to-terms).
This record supersedes 0097.

### Consequences

* Good, because a word such as "outage" can be defined for a criterion at `untested`, although the system has nothing for it.
* Good, because a term that is left over when an ID is withdrawn is found.
* Bad, because a term cannot be declared before a criterion refers to it.
* Bad, because Kukw does not find that the code treats a term without a type in a way that does not fit its definition.

## Pros and Cons of the Options

### A term that no criterion refers to, and a type linked to a term that no code follows

* Good, because each report names something that is missing for a claim, or left over.

### These, and a term without a type

* Good, because every term leads to code.
* Bad, because a word of the world outside the system could not be a term.

### Neither

* Good, because terms can be collected before the criteria that use them.
* Bad, because the glossary and the code drift apart without being seen.
