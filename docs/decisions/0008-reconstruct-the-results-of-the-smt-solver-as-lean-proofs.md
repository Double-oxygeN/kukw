---
status: accepted
date: 2026-12-16
---

# Reconstruct the results of the SMT solver as Lean proofs

## Context and Problem Statement

Veil proves the properties of a model with an SMT solver.
By default, `#check_invariants` trusts the results of the solver and closes the goals it sends there with a `sorry`, which does not appear in the source text, and a failed model check or proof can be turned into an info message.
A requirement reaches the formal level "proved" only with proofs that are complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).
Are the results of the SMT solver trusted in the formal base?

## Decision Drivers

* A proof is checked by Lean, not by trusting another tool.
* A failed model check or proof fails the build.

## Considered Options

* No; they are reconstructed as Lean proofs, and a failed check is an error
* Yes; the solver is trusted

## Decision Outcome

Chosen option: "No; they are reconstructed as Lean proofs, and a failed check is an error", because Lean then checks every result of the solver.
The options and what a spec does with a goal that cannot be reconstructed are described in [docs/formal-base.md](../formal-base.md#specs); `CHECK_001` and `TRACE_002` state how the proofs are checked.

### Consequences

* Good, because every proof of the formal base is checked by Lean.
* Bad, because the build takes longer, and some goals have to be proved by hand.

## Pros and Cons of the Options

### No; they are reconstructed as Lean proofs, and a failed check is an error

* Good, because every proof of the formal base is checked by Lean.
* Bad, because reconstructing proofs is slower than trusting the solver, and some goals have to be proved by hand.

### Yes; the solver is trusted

* Good, because the build is faster.
* Bad, because a requirement could not be proved without trusting the solver.
