---
status: accepted
date: 2026-12-29
---

# Name a component of a Veil model below the model

## Context and Problem Statement

A component of the state or the theory of a Veil model can represent a term (0112, "Represent a term by a declaration of any kind but a claim"), so that specs link it and code follows it.
It is no declaration of its own in Lean: Veil makes a field of a structure of it, such as `Warehouse.State.reserved_for`, or `Warehouse.Theory.near` when it is immutable.
What does a link, a `kukw:` comment or the output of Kukw call it?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A comment of the implementation does not depend on how Veil works inside.
* A component is named as the other declarations of its model are.

## Considered Options

* By the model and the component, such as `Warehouse.reserved_for`
* By the field that Veil makes of it, such as `Warehouse.State.reserved_for`

## Decision Outcome

Chosen option: "By the model and the component, such as `Warehouse.reserved_for`", because this is what the spec writes, as for an action or a ghost relation.

A value of an `enum` of a model has only a name that Veil makes, such as `Warehouse.zone_EnumClass.chilled`. For the same reason, it is not linked under this name: the spec gives it one of its own, such as with a ghost relation, as it does for a basic type of the model.

The rules are stated by `TRACE_005` and `TRACE_006`, and described in [docs/formal-base.md](../formal-base.md#links-to-terms).

### Consequences

* Good, because a comment stays right when a component becomes immutable.
* Bad, because Kukw translates between the two names, and depends on the names of the two structures of Veil.

## Pros and Cons of the Options

### By the model and the component, such as `Warehouse.reserved_for`

* Good, because a reader of the comment finds the name in the spec.
* Bad, because Lean does not know this name.

### By the field that Veil makes of it, such as `Warehouse.State.reserved_for`

* Good, because Lean resolves it like any other name.
* Bad, because no spec writes this name.
