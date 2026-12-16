---
status: accepted
date: 2026-12-16
---

# Keep the checks of a Veil model in its module

## Context and Problem Statement

Veil checks a model and proves its properties with commands written in the same `veil module … end` block as the model, which run when the module is built.
Where are the model checks and the proofs of a Veil model?

## Decision Drivers

* A spec is written as Veil expects.
* A failed model check or proof is reported next to the model.

## Considered Options

* In the module of the model, in its block
* In libraries of their own, such as `ModelChecks` and `Proofs`

## Decision Outcome

Chosen option: "In the module of the model, in its block", because Veil writes the checks of a model inside its block.
The specs are described in [docs/formal-base.md](../formal-base.md#specs).

### Consequences

* Good, because a counterexample or a failed proof is reported next to the model.
* Bad, because model checks and proofs are linked through the properties they check, not as files of their own.

## Pros and Cons of the Options

### In the module of the model, in its block

* Good, because a model and its checks stay in one block, as Veil expects.
* Bad, because the model check and the proof of a spec are not files of their own, so links point to declarations inside the module.

### In libraries of their own, such as `ModelChecks` and `Proofs`

* Good, because each step of the cycle has its own files.
* Bad, because Veil writes the checks of a model inside its block, and neither Veil nor its examples split them into other modules.
