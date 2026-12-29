---
status: accepted
date: 2026-12-29
---

# Let code follow the definitions that the propositions of any criterion use

## Context and Problem Statement

0107, "Let the implementation name only the declarations that it follows", has code name after `follows` the definitions of the specs that it corresponds to.
0105, "Let code follow the definitions that the propositions of its criteria use", accepted the ones that the propositions of the criteria in the same comment use.
A comment names no criterion any more, so there is none to compare a definition with.
Which definitions does Kukw accept after `follows`?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A definition that no claim depends on is found by a machine, because following it connects the code to no proof.
* The counterpart of code can be named, also when it is a helper in the specs or an action of a Veil model.
* A spec needs no link that only the implementation uses.

## Considered Options

* The definitions that a proposition of any criterion uses, directly or through other definitions, and the actions of the Veil model of a linked property
* Only the definitions that a proposition of a criterion names
* Every definition of the formal base
* The definitions that a spec links to a criterion

## Decision Outcome

Chosen option: "The definitions that a proposition of any criterion uses, directly or through other definitions, and the actions of the Veil model of a linked property", because a claim depends on each of them.
0105 compared the options on 75 pieces of code: this one accepted the counterpart of each of the 74 that have one, and the definitions that a proposition names itself only that of 63.
In the specs that were looked at, 153 of 399 definitions are accepted.

- The initializer of a Veil model counts as an action.
- What a type is defined with counts too, such as a predicate in its constraint.
- A declaration of a Veil model that a spec links to a criterion beside its properties, such as a ghost relation, is accepted too. It is enough for 0108, "Show that a criterion is implemented by the definitions that its propositions name".
- A theorem, a property, a trusted invariant, and a field or a constructor of a type are not accepted. A type is accepted only where a spec links it to a term.
- This is wider than what 0118, "Count as a use of a declaration what a proposition names, and not what definitions contain", counts. There, a use has to be seen in the proposition itself. Here, the question is whether a claim depends on the definition.

The rules are stated by `TRACE_005`, and described in [docs/trace-links.md](../trace-links.md#code-and-definitions).
This record supersedes 0105.

### Consequences

* Good, because code can follow a helper, such as the part of a check that reports one kind of error, without a proposition of its own.
* Good, because a definition that only helps a proof, or that no criterion rests on, is reported.
* Bad, because a definition of another part of the specs is accepted, although it has nothing to do with the code. Review finds it.
* Bad, because every action of a model is accepted for each of its properties, also one that the property does not speak of.
* Bad, because Kukw depends on how Veil names the transition of an action.

## Pros and Cons of the Options

### The definitions that a proposition of any criterion uses, directly or through other definitions, and the actions of the Veil model of a linked property

* Good, because it accepts every counterpart that was looked at.
* Bad, because a large definition brings in all that it uses.

### Only the definitions that a proposition of a criterion names

* Good, because a reader sees them in the proposition.
* Bad, because the counterpart of some code cannot be named, or a proposition has to be added for it.

### Every definition of the formal base

* Good, because it is the simplest rule.
* Bad, because a wrong name is found only when it does not exist.

### The definitions that a spec links to a criterion

* Good, because the spec says which definitions belong to a criterion.
* Bad, because a link to a criterion then no longer says that something formalizes it, and each helper needs a link.
