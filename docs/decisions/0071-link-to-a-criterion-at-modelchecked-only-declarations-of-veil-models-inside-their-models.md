---
status: accepted
date: 2026-12-19
---

# Link to a criterion at modelChecked only declarations of Veil models inside their models

## Context and Problem Statement

A criterion whose decided verification level is `modelChecked` is formalized by a Veil model and checked by `#model_check`, as decided in 0066, "Decide the verification level of each acceptance criterion during clarification".
Each pattern of EARS maps onto a Veil model: the response onto a property, and the condition onto the rest of the model, such as an action or the ghost state that an action sets.
A property written with ghost flags, such as `shown_not_next = false`, has the condition of its criterion in the actions that set the flags, which a link to the property alone does not show.
This was clarified in [#106](https://github.com/Double-oxygeN/kukw/issues/106).
What may a spec link to a criterion at `modelChecked`?

## Decision Drivers

* Something linked to the criterion is model checked.
* A review can check that what is checked has the condition that the criterion names.
* What a link names is checked by the machine.

## Considered Options

* Only declarations of Veil models, each linked inside its model, at least one of them a property
* Only properties of Veil models, linked inside their models
* Any declaration, as long as one of them is a property of a Veil model

## Decision Outcome

Chosen option: "Only declarations of Veil models, each linked inside its model, at least one of them a property", because the property is what is model checked, and the other declarations of its model, such as its actions, are where the condition of the criterion is, so a review sees both.
Which slot of the pattern a declaration formalizes is checked by review, not by the machine.
The rules are stated by `TRACE_003`, and the mapping of the patterns onto a Veil model is described in [docs/formal-base.md](../formal-base.md#ears-and-veil).

### Consequences

* Good, because a criterion at `modelChecked` with nothing model checked fails a check.
* Good, because the condition of a property with ghost flags can be reviewed.
* Bad, because a theorem or a Lean definition that helps to read a model cannot be linked to the criterion.

## Pros and Cons of the Options

### Only declarations of Veil models, each linked inside its model, at least one of them a property

* Good, because everything that is linked belongs to the model that is checked.
* Bad, because `formalizes` has to find out which declarations belong to the model.

### Only properties of Veil models, linked inside their models

* Good, because every link is model checked.
* Bad, because the condition of a property written with ghost flags cannot be linked.

### Any declaration, as long as one of them is a property of a Veil model

* Good, because a spec may link anything that helps to read it.
* Bad, because a criterion can then be linked to declarations that nothing checks against it, such as a definition outside the model.
