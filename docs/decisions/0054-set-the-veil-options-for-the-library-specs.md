---
status: accepted
date: 2026-12-16
---

# Set the Veil options for the library `Specs`

## Context and Problem Statement

The specs reconstruct the results of the SMT solver as Lean proofs and fail the build on a failed check, through the Veil options `veil.smt.trust` and `veil.violationIsError`.
These options can be set for a library or in each module.
Where are the Veil options of the formal base set?

## Decision Drivers

* A new spec cannot forget the setting.

## Considered Options

* For the library `Specs`
* In each spec module

## Decision Outcome

Chosen option: "For the library `Specs`", because a new spec then cannot forget the setting.
The options are described in [docs/formal-base.md](../formal-base.md#specs).

### Consequences

* Good, because every spec uses the same options.
* Bad, because a spec module could still set the options itself. Setting `veil.violationIsError` to `false` adds no axiom, so only review finds it. With `veil.smt.trust` set to `true`, a goal that the SMT solver proves is closed with `sorry`, which a check of the axioms finds only in the proofs of a criterion at `proved`.

## Pros and Cons of the Options

### For the library `Specs`

* Good, because a new spec cannot forget the setting.
* Bad, because a spec does not show its own options.

### In each spec module

* Good, because a spec shows its own options.
* Bad, because a new spec can forget them.
