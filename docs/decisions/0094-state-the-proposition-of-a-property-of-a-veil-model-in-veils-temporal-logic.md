---
status: accepted
date: 2026-12-25
---

# State the proposition of a property of a Veil model in Veil's temporal logic

## Context and Problem Statement

A criterion to be proved is linked to theorems, with the propositions that they prove, or to properties of Veil models.
0017, "Find the proof of a property of a Veil model from the model", took as the proof of a linked property every theorem that `#gen_theorems` adds for the verification conditions of its model.
A link to a property stated no proposition: it did not say that the property holds in every reachable state, and a property such as `redeclared = false` did not say what sets the flag.
Trials for [#133](https://github.com/Double-oxygeN/kukw/issues/133) and [#60](https://github.com/Double-oxygeN/kukw/issues/60) showed that a proposition over the reachable states can be built from the theorems of the verification conditions, and that Veil's own `temporal` and `prove_temporal_by` can state and prove one that names the actions of the model.
In what form does a link state what a property of a Veil model claims, and what is its proof?

## Decision Drivers

* The trust in a proved criterion rests on definitions outside Kukw, as far as it can.
* A proposition is written from its criterion, and says when it holds without ghost state.
* Safety, conditions on actions and liveness are written in one form.
* What a machine can decide, such as which theorems prove the invariants of a model, is not written by hand.

## Considered Options

* A formula of Veil's linear temporal logic, with the meaning and the theorem that Veil gives it
* The expression of the property alone, which Kukw completes to a theorem over the reachable states
* The whole proposition over the reachable states, written in Lean
* No proposition: Kukw shows that the property holds in every reachable state

## Decision Outcome

Chosen option: "A formula of Veil's linear temporal logic, with the meaning and the theorem that Veil gives it", because Kukw then gives a proposition no meaning of its own, and one form covers what a system always, next and eventually does.
Veil reads the formula of a link as it reads that of `temporal`, and Kukw compares the two.
The proof is the theorem of `prove_temporal_by`, together with the theorems of the verification conditions, which are still found from what Veil records: they prove the invariants that Veil's theorem assumes.
The links are stated by `TRACE_001`, the proofs by `TRACE_002`, and the links that are not allowed by `TRACE_003`.
How the formulas are written is described in [docs/formal-base.md](../formal-base.md#temporal-propositions).
This record supersedes 0017.

### Consequences

* Good, because a link says what holds and when, and the definitions of the terms of a criterion can be used in it.
* Good, because a proposition can be compared with its criterion without reading the actions of the model.
* Good, because no verification condition is left out.
* Bad, because the formula is written twice, at the property and at the link.
* Bad, because each property needs a proof by hand, where the theorems of the verification conditions needed none.
* Bad, because the meaning of the formulas is limited to infinite runs, which 0095, "Require a proof that every state of a Veil model has a next one", makes up for.
* Bad, because Kukw depends on how Veil reads formulas, names its theorems and records its verification conditions, which may change with Veil.

## Pros and Cons of the Options

### A formula of Veil's linear temporal logic, with the meaning and the theorem that Veil gives it

* Good, because the meaning, the statement and the proof are Veil's.
* Good, because a formula can name an action, so no ghost flag is needed.
* Bad, because a proof by hand is needed for each property.

### The expression of the property alone, which Kukw completes to a theorem over the reachable states

* Good, because it is short, and no further proof is written.
* Bad, because Kukw builds the theorem, so the trust in it rests on Kukw.
* Bad, because the link does not say that it means every reachable state, and it cannot name an action.

### The whole proposition over the reachable states, written in Lean

* Good, because nothing is left to be completed.
* Bad, because every link repeats the types, the instances and the transition system of the model.
* Bad, because liveness needs a definition of runs.

### No proposition: Kukw shows that the property holds in every reachable state

* Good, because nothing is written twice.
* Bad, because what a property with a ghost flag means stays in the actions, and nothing states what formalizes the criterion.
