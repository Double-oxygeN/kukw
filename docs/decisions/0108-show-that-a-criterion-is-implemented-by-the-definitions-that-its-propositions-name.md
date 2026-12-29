---
status: accepted
date: 2026-12-29
---

# Show that a criterion is implemented by the definitions that its propositions name

## Context and Problem Statement

0107, "Let the implementation name only the declarations that it follows", has no comment that names a criterion as implemented.
0106, "Require a definition to follow where a criterion is formalized", rested on such comments: it reported each of them that named a criterion at `modelChecked` or `proved` and no definition of it.
A criterion can still have complete proofs while no code corresponds to what they speak of.
When does Kukw take a formalized criterion as implemented?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* Code that no proof covers is not taken for proved.
* A criterion without any code is found by a machine.
* A helper that many definitions use does not make criteria count as implemented.

## Considered Options

* When code follows a definition that its propositions name themselves, or an action of the Veil model of its property
* When code follows a definition that its propositions use, however indirectly
* When code follows every definition that its propositions name

## Decision Outcome

Chosen option: "When code follows a definition that its propositions name themselves, or an action of the Veil model of its property", because such a definition is what the claim is about, and a missing one can be told without a judgment.

- Only a criterion at `modelChecked` or `proved` that a proposition formalizes is asked for. One without a proposition is reported for that instead.
- What code does before the specs start or after they end, such as reading a file or printing a result, is stated by a criterion of its own at `tested`, as 0106 had it. The text of a spec names the criterion of each value that it takes as given.
- A definition that no code follows is not reported, because many only help to state a proposition.

The rules are stated by `TRACE_007`, and described in [docs/trace-links.md](../trace-links.md#code-and-definitions).
This record supersedes 0106.

### Consequences

* Good, because `kukw check-links` fails for a criterion whose proofs speak of nothing that code corresponds to.
* Bad, because one definition with code is enough, also when others that the propositions name have none.
* Bad, because a criterion whose propositions name no definition of the specs cannot be implemented without an error, so its spec has to define what it speaks of.
* Bad, because every action of a model counts for each of its properties, also one that the property does not speak of.

## Pros and Cons of the Options

### When code follows a definition that its propositions name themselves, or an action of the Veil model of its property

* Good, because the median of implementations for a criterion is 2 in the specs that were looked at, as it was with comments that name criteria.

### When code follows a definition that its propositions use, however indirectly

* Good, because it is the rule for what code can follow.
* Bad, because the median is 6, and 75 of 86 criteria would count as implemented without any of the code that named them.

### When code follows every definition that its propositions name

* Good, because nothing that a claim is about is left without code.
* Bad, because many definitions have no counterpart, such as one that only helps to state a proposition.
