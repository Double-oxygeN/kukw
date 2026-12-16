---
status: accepted
date: 2026-12-16
---

# Formalize in Lean without Veil what needs no transition system

## Context and Problem Statement

Veil specifies and verifies transition systems: a state that actions change.
Some requirements, or parts of them, are about something that is not a transition system, such as a function on data or the text of a format.
For example, a requirement may say that a number is padded with zeros to three digits, and that `1000` follows `999`.
A Veil model can treat numbers only as an abstract sort, so this can be stated in a Veil model only through an abstraction, or it is left to tests.
How is a requirement formalized when what it is about is not a transition system?

## Decision Drivers

* A requirement is formalized as directly as possible, so that review can compare the statement with the formal text without an abstraction in between.
* What can be proved is proved, not left to tests.
* Specs are linked and checked the same way, whatever they are written in.

## Considered Options

* Lean definitions and theorems, without Veil
* A Veil model in every case
* Tests only

## Decision Outcome

Chosen option: "Lean definitions and theorems, without Veil", because what can be proved without Veil is proved most directly in Lean, and modeling it in Veil is a detour.
The two kinds of spec modules are described in [docs/formal-base.md](../formal-base.md#specs).

### Consequences

* Good, because a function is stated and proved as itself, and its module builds without Veil's model checker and SMT solver.
* Bad, because there is no model checker to find counterexamples, so a requirement formalized only in Lean is decided as "specified" or "proved", never "model-checked".

## Pros and Cons of the Options

### Lean definitions and theorems, without Veil

* Good, because a function is stated and proved as itself.
* Bad, because there is no model checker to find counterexamples.

### A Veil model in every case

* Good, because every spec has the same form.
* Bad, because data has to be abstracted into sorts and relations, and the property that is proved is about the abstraction, not about the data.

### Tests only

* Good, because nothing has to be formalized.
* Bad, because what could be proved is only sampled, and the formal level decided for the requirement does not cover it.
