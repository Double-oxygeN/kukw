---
status: accepted
date: 2026-12-16
---

# Reconstruct the results of the SMT solver as Lean proofs

## Context and Problem Statement

Veil proves the properties of a model with an SMT solver.
By default, `#check_invariants` trusts the results of the solver and closes the goals it sends there with a `sorry`, which does not appear in the source text, and a failed model check or proof can be turned into an info message.
A requirement reaches the formal level "proved" only with proofs that are complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).
How are the results of the SMT solver used in the formal base?

## Decision Drivers

* A proof is checked by Lean, not by trusting another tool.
* A failed model check or proof fails the build.
* A new spec cannot forget the setting.

## Considered Options

* Reconstruct them as Lean proofs, set for the library `Specs`
* Reconstruct them as Lean proofs, set in each spec module
* Trust the SMT solver

## Decision Outcome

Chosen option: "Reconstruct them as Lean proofs, set for the library `Specs`", because Lean then checks every result of the solver, and no spec can leave the setting out.
The options and what a spec does with a goal that cannot be reconstructed are described in [docs/formal-base.md](../formal-base.md#specs); `CHECK_001` and `TRACE_002` state how the proofs are checked.

### Consequences

* Good, because every proof of the formal base is checked by Lean.
* Bad, because reconstructing proofs is slower than trusting the solver, and some goals have to be proved by hand.
* Bad, because a spec module could still set the options itself, which only a check of the axioms of its declarations finds.

## Pros and Cons of the Options

### Reconstruct them as Lean proofs, set for the library `Specs`

* Good, because a new spec cannot forget the setting.
* Bad, because every spec pays the cost of reconstruction.

### Reconstruct them as Lean proofs, set in each spec module

* Good, because a spec shows its own options.
* Bad, because a new spec can forget them.

### Trust the SMT solver

* Good, because the build is faster.
* Bad, because a requirement could not be proved without trusting the solver.
