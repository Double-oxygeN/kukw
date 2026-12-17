---
status: proposed
date: 2026-12-17
---

# Combine the patterns of a criterion in the order of EARS

## Context and Problem Statement

A criterion gives its pattern of [EARS](https://alistairmavin.com/ears/) with fixed keywords and a string for each slot, as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
EARS combines its patterns into complex ones, such as "While <state>, if <trigger>, then the system shall <response>".
The [draft](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7573818455) needed such criteria, for example for an error that is reported only in a given state.
Can a criterion combine patterns?

## Decision Drivers

* A condition is stated in the slot that says what kind of condition it is: a feature, a state, an event or an unwanted case.
* The combinations that are accepted are few and checked.

## Considered Options

* Combinations, with the keywords in the order of EARS
* One pattern per criterion

## Decision Outcome

Chosen option: "Combinations, with the keywords in the order of EARS", because a state and an event, or a state and an unwanted case, then each keep a slot of their own, which a reviewer compares with a guard and a transition of a spec.
The keywords come in the order of EARS: a feature, a state, then an event or an unwanted case but not both, then the response.
The concrete syntax is to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because each condition of a complex criterion is stated in its own slot.
* Bad, because the syntax accepts more forms, and rejects the keywords in another order.

## Pros and Cons of the Options

### Combinations, with the keywords in the order of EARS

* Good, because it is the grammar of EARS, which readers who know EARS expect.
* Bad, because a criterion with many slots is long.

### One pattern per criterion

* Good, because the syntax is simple.
* Bad, because a state and an event are merged into one slot, and the kind of each condition is lost.
