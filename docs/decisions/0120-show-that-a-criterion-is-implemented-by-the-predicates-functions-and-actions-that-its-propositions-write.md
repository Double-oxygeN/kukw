---
status: accepted
date: 2026-12-30
---

# Show that a criterion is implemented by the predicates, functions and actions that its propositions write

## Context and Problem Statement

0108, "Show that a criterion is implemented by the definitions that its propositions name", took a formalized criterion as implemented when code follows a definition that its propositions name, or any action of the Veil model of its property.
Code can now follow types that represent no term and components of the state too (0121, "Let code follow the definitions and the types that the propositions of any criterion use").
Such a link says that the code records something, and not that it does anything.
In a small example of a warehouse, the fields for the stock and the reservations hid that no code shipped an item.
When does Kukw take a formalized criterion as implemented?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* Code that no proof covers is not taken for proved.
* A criterion without any code that does what it says is found by a machine.
* A helper that many definitions use does not make criteria count as implemented.

## Considered Options

* When code follows a predicate, a function or an action that its propositions write, or any action of the model when they write none
* When code follows any word of its propositions, also a type or a component of the state
* When code follows a definition that its propositions name, or any action of the Veil model of its property
* When code follows every predicate, function and action that its propositions write
* When code follows a function or an action that its propositions write, and a predicate only when they write neither

## Decision Outcome

Chosen option: "When code follows a predicate, a function or an action that its propositions write, or any action of the model when they write none", because these are what the claim says that the system does or decides.

- What a proposition writes are its words, as 0119, "Take as the words of a proposition what it names and its text writes", decides.
- A property that writes no action, such as an invariant, rests on every action of its model. What initializes the model is no action.
- A declaration that a spec links to the criterion without a claim, such as an action beside a property, shows nothing by itself.
- Only a criterion at `modelChecked` or `proved` that a proposition formalizes is asked for. One without a proposition is reported for that instead.
- A definition that no code follows is not reported, because many only help to state a proposition.

The rules are stated by `TRACE_007`, and described in [docs/trace-links.md](../trace-links.md#code-and-definitions).
This record supersedes 0108.

### Consequences

* Good, because `kukw check-links` fails for a criterion whose code only records something.
* Good, because a formula that names an action asks for the code of this action, and not of any other.
* Bad, because one declaration with code is enough, also when others that the propositions write have none. For `∀ o, isShipped o → isShipped (update o)`, code that follows only `isShipped`, and decides whether an order is shipped, hides that no code updates an order. `kukw show-requirements` shows `update` without code, and review asks about it.
* Bad, because a criterion whose propositions speak only of types cannot be implemented without an error, so a proposition has to name what the code decides, such as the predicate of a constraint.
* Bad, because for an invariant the code of any action counts.

## Pros and Cons of the Options

### When code follows a predicate, a function or an action that its propositions write, or any action of the model when they write none

* Good, because a reader sees in the proposition what is asked for.
* Neutral, because in the specs that were looked at, 3 of 83 criteria no longer counted as implemented. For two, a proposition about the predicate was added, and for one, a function of the code had lacked its link.

### When code follows any word of its propositions, also a type or a component of the state

* Good, because no word is treated in a way of its own.
* Bad, because a type that every proposition speaks of, such as that of a criterion, makes all of them count as implemented.

### When code follows a definition that its propositions name, or any action of the Veil model of its property

* Good, because it is what held before.
* Bad, because the code of any action is enough for a formula that speaks of another one.

### When code follows every predicate, function and action that its propositions write

* Good, because nothing that a claim is about is left without code.
* Bad, because many definitions have no counterpart, such as one that only helps to state a proposition. In the specs that were looked at, 23 of 106 have none, and 30 of 84 criteria would be reported.

### When code follows a function or an action that its propositions write, and a predicate only when they write neither

* Good, because code that only decides the condition of a proposition would not be enough.
* Bad, because the kind of a declaration does not tell its part in the proposition: a predicate can be what the code decides, and the same condition is a function when it gives a `Bool`.
