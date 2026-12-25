---
status: proposed
date: 2026-12-25
---

# Require a proof that every state of a Veil model has a next one

## Context and Problem Statement

A link from a criterion to be proved to a property of a Veil model states a formula of Veil's linear temporal logic, as decided in 0094, "State the proposition of a property of a Veil model in Veil's temporal logic".
Veil's formulas speak of the infinite runs of a model.
In a model that gets stuck, a state that is reached but belongs to no infinite run is left out: in a trial for [#133](https://github.com/Double-oxygeN/kukw/issues/133), `□ ⌜ flag = false ⌝` was proved, with standard axioms only, for a model whose only step sets the flag.
The same claim as a `safety` property is not proved.
What keeps such a link from being accepted?

## Decision Drivers

* A claim that a reachable state violates is not accepted as proved.
* The meaning of a formula stays Veil's.
* What a machine can check is not left to review.

## Considered Options

* The model proves, with `prove_progress_by`, that every state that satisfies its invariants has a next one
* Kukw reads `□` as a claim about every reachable state
* Review checks that a model does not get stuck

## Decision Outcome

Chosen option: "The model proves, with `prove_progress_by`, that every state that satisfies its invariants has a next one", because every state that the model reaches is then in an infinite run, so no formula leaves one out, and no formula changes its meaning.
The statement is written with the assumptions, the invariants and the transitions that Veil defines for the model.
The command and the error of a link without the proof are stated by `TRACE_001`, and the check of the proof by `TRACE_002`.

### Consequences

* Good, because a link to a property that holds only because the model gets stuck is an error of the build.
* Good, because the proof is given once for a model, and is short when an action is always possible.
* Bad, because a model that ends normally needs an action that does nothing.

## Pros and Cons of the Options

### The model proves, with `prove_progress_by`, that every state that satisfies its invariants has a next one

* Good, because a machine checks it, for every size of the model.
* Bad, because it is one more proof.

### Kukw reads `□` as a claim about every reachable state

* Good, because nothing more is proved by hand.
* Bad, because Kukw gives a formula of Veil another meaning, and has to do so for every operator.

### Review checks that a model does not get stuck

* Good, because nothing is added to a spec.
* Bad, because the check is weaker than that of the `safety` properties that were linked before.
