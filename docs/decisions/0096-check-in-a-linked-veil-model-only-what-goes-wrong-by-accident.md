---
status: accepted
date: 2026-12-26
---

# Check in a linked Veil model only what goes wrong by accident

## Context and Problem Statement

A link from a criterion to be proved to a property of a Veil model states a formula, as decided in 0094, "State the proposition of a property of a Veil model in Veil's temporal logic".
Veil proves it about the model that it has recorded, which can be another one than the source seems to declare: Veil leaves an action out when a scope ends, reads a variable as a component of the state of the same name, or goes on without a command that it has rejected.
[#133](https://github.com/Double-oxygeN/kukw/issues/133) asked that no check can be avoided outside what review checks, so each gap of this kind that was found got a check of its own, also one that opens only when the source hides an error with `#guard_msgs`.
These checks and their data became more than a fifth of the implementation, and each had cases that it missed or right models that it rejected.
This was asked in [#142](https://github.com/Double-oxygeN/kukw/issues/142).
Which differences between a linked Veil model and its source does Kukw report, and which are left to review?

## Decision Drivers

* An author who makes a mistake learns of it from the machine.
* What the machine does not check can be seen in the source by a reviewer.
* A check is worth its code, and the right models that it rejects.
* Kukw depends on as little as possible of how Veil works inside.

## Considered Options

* The machine finds what goes wrong by accident, and review finds what is hidden on purpose
* No check can be avoided outside what review checks
* Kukw checks nothing about the model, and review does

## Decision Outcome

Chosen option: "The machine finds what goes wrong by accident, and review finds what is hidden on purpose", because a mistake that shows no error is not seen by its author or a reviewer, while a hidden error, or a declaration called like a constant of Lean, is written in the source.
Kukw checks the names of variables and components, the state that ghost relations are given, the actions that are lost when a scope ends, and that the model has no `program`, as `TRACE_001` states.
It does not check whether `#guard_msgs` hides an error: where nothing hides it, the error fails the build.
Nor does it check whether a declaration or a variable takes the place of a constant that Veil writes, such as `And`: no model of Veil's examples or of Kukw has one.
What review checks is described in [docs/formal-base.md](../formal-base.md#temporal-propositions).
The checks that make up for a gap of Veil are listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit), to be reconsidered when Veil closes it.

### Consequences

* Good, because each check that is left finds a mistake that ordinary code can contain.
* Good, because Kukw keeps no list of the constants that Veil writes, and nothing beside the environment of Lean.
* Bad, because a link to a model with a hidden error builds, and only review finds it.
* Bad, because whether a mistake happens by accident is a judgment, and a new gap needs one too.

## Pros and Cons of the Options

### The machine finds what goes wrong by accident, and review finds what is hidden on purpose

* Good, because the checks stay few, and each has a rule that is simple to state.
* Bad, because review has to look for `#guard_msgs` and for names such as `And` in a model.

### No check can be avoided outside what review checks

* Good, because a link with a formula that builds says more about its model.
* Bad, because every gap of Veil needs a check, and it is never known that all of them are found.
* Bad, because the checks follow in detail how Veil and Lean read a model, and change with Veil.

### Kukw checks nothing about the model, and review does

* Good, because Kukw has no code for it.
* Bad, because a mistake such as a lost action shows no error, and a reviewer has to know how Veil works to see it.
