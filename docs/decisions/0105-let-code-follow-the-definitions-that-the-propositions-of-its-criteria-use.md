---
status: accepted
date: 2026-12-28
---

# Let code follow the definitions that the propositions of its criteria use

## Context and Problem Statement

0104, "Link claims to criteria, types to terms, and code to definitions", has code that implements a criterion name after `follows` the definitions of the specs that it corresponds to.
A definition is linked to no criterion itself.
Kukw records what the proposition of a link names, for 0102, "Count as a use of a type what a proposition names, and not what definitions contain".
Which definitions does Kukw accept after `follows`?
This was asked in [#153](https://github.com/Double-oxygeN/kukw/issues/153).

## Decision Drivers

* A definition that has nothing to do with the criterion is found by a machine.
* The counterpart of code can be named, also when it is a helper in the specs or an action of a Veil model.
* A spec needs no link that only the implementation uses.

## Considered Options

* The definitions that a proposition of the criterion uses, directly or through other definitions, and the actions of the Veil model of a linked property
* Only the definitions that a proposition of the criterion names
* Every definition of the formal base
* The definitions that a spec links to the criterion

## Decision Outcome

Chosen option: "The definitions that a proposition of the criterion uses, directly or through other definitions, and the actions of the Veil model of a linked property", because the claim depends on each of them, and every counterpart that was looked at is one of them.

The options were compared on 75 pieces of code that name a criterion that a spec formalizes, one of which has no counterpart, and on the 447 definitions of the specs:

| Option | Code whose counterpart is accepted | Definitions accepted for one comment, on average |
| --- | --- | --- |
| Named by a proposition | 63 | 0.9 % |
| Or used through definitions and types | 69 | 2.4 % |
| Or an action of the model (chosen) | 74 | not measured |

- The initializer of a Veil model counts as an action.
- What a type is defined with counts too, such as a predicate in its constraint, although the type itself is not accepted.
- A declaration of a Veil model that a spec links to the criterion beside its properties, such as a ghost relation, is accepted too, because the spec says that it belongs to the criterion. It is enough for 0106, "Require a definition to follow where a criterion is formalized".
- A theorem, a property, a trusted invariant, a type, and a field or a constructor of a type are not accepted.
- This is wider than what 0102 counts as a use of a type. There, a use has to be seen in the proposition itself. Here, the question is whether the claim depends on the definition.
- The rules are stated by `TRACE_005`, and described in [docs/trace-links.md](../trace-links.md#code-and-definitions).

### Consequences

* Good, because code can follow a helper, such as the part of a check that reports one kind of error, without a proposition of its own.
* Good, because a definition of another part of the specs is reported.
* Bad, because a definition that the claim depends on, but that is not the counterpart of the code, is accepted. Review finds it.
* Bad, because every action of a model is accepted for each of its properties, also one that the property does not speak of.
* Bad, because Kukw depends on how Veil names the transition of an action.

## Pros and Cons of the Options

### The definitions that a proposition of the criterion uses, directly or through other definitions, and the actions of the Veil model of a linked property

* Good, because it accepts every counterpart that was looked at.
* Bad, because a large definition brings in all that it uses.

### Only the definitions that a proposition of the criterion names

* Good, because a reader sees them in the proposition.
* Bad, because the counterpart of some code cannot be named, or a proposition has to be added for it.

### Every definition of the formal base

* Good, because it is the simplest rule.
* Bad, because a wrong name is found only when it does not exist.

### The definitions that a spec links to the criterion

* Good, because the spec says which definitions belong to a criterion.
* Bad, because a link to a criterion then no longer says that something formalizes it, and each helper needs a link.
