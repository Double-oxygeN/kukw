---
status: accepted
date: 2026-12-20
---

# Leave mutations of a Veil model to review

## Context and Problem Statement

A criterion can hold in a Veil model only because of a guard: the `require` of an action rules out what the criterion forbids, and no property states it, so removing the guard fails nothing.
A property written with ghost flags can also hold vacuously, when no reachable step sets the flags.
A mutation, such as a model without a guard, shows which property depends on which part of the model: the model check of the mutated model has to fail.
With the pinned revision of Veil, there is no support for mutations: a mutated model is a copy of the model, changed by hand.
0071, "Link to a criterion at modelChecked only declarations of Veil models inside their models", lets a spec link the actions of a criterion beside its properties, so that a review sees the condition of a property.
This was asked in [#53](https://github.com/Double-oxygeN/kukw/issues/53).
Are mutations of a Veil model recorded with the spec and repeated?

## Decision Drivers

* A criterion at `modelChecked` is checked by a property, not only by a guard.
* What the machine checks repeats after every change to the model.
* A spec stays one model, which a review reads as it is.
* Kukw depends only on what Veil offers as its interface.

## Considered Options

* Kukw does not record or repeat mutations; review checks that each criterion is stated by a property, not only by a guard
* A spec records mutated models, each with the criterion that it guards and the change it makes, and their model checks are expected to fail in every build
* Kukw makes the mutations itself, such as removing each `require` of an action that is linked to a criterion, and expects a property linked to the criterion to fail

## Decision Outcome

Chosen option: "Kukw does not record or repeat mutations; review checks that each criterion is stated by a property, not only by a guard", because a mutated model is a copy of the model that has to be kept in step with it, and making mutations in Kukw depends on how Veil builds a model, while a review reads the model, and the actions that a spec links beside the properties, as 0071 allows, show it the condition of a criterion.
How a review checks it is described in [docs/formal-base.md](../formal-base.md#ears-and-veil).
This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit), to be reconsidered when Veil supports mutations of a model.

### Consequences

* Good, because a spec stays one model, and Kukw depends on nothing inside Veil.
* Bad, because a criterion that holds only because of a guard, or a ghost flag that no reachable step sets, is found only by a review, and nothing repeats it after a change to the model.
* Bad, because a mutation that a review tries by hand is not recorded with the spec.

## Pros and Cons of the Options

### Kukw does not record or repeat mutations; review checks that each criterion is stated by a property, not only by a guard

* Good, because nothing changes in Kukw, and a review reads one model.
* Bad, because the machine checks nothing more than that a property is linked.

### A spec records mutated models, each with the criterion that it guards and the change it makes, and their model checks are expected to fail in every build

* Good, because each mutation is repeated in every build and shows which criterion it guards.
* Bad, because each mutated model is a copy of the model, which every change to the model has to follow.
* Bad, because a model check that fails as expected and a model check that fails for another reason, such as an error in the mutated model, have to be told apart.

### Kukw makes the mutations itself, such as removing each `require` of an action that is linked to a criterion, and expects a property linked to the criterion to fail

* Good, because the mutations follow the model without copies, and are repeated in every build.
* Bad, because Kukw has to change a Veil model before Veil builds it, which depends on how Veil builds a model.
* Bad, because a guard that is needed for another reason, such as keeping a value in its range, would be mutated too, and a spec would have to mark such guards.
