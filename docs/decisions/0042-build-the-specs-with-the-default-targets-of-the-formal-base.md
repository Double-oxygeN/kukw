---
status: accepted
date: 2026-12-16
---

# Build the specs with the default targets of the formal base

## Context and Problem Statement

Model checks and proofs run when the spec modules are built, and take longer with every spec.
Are the specs built with the default targets of the formal base?

## Decision Drivers

* Every spec, model check and proof is checked on every change.

## Considered Options

* In the default targets, every module of the libraries
* Outside the default targets, checked in a separate step

## Decision Outcome

Chosen option: "In the default targets, every module of the libraries", because every spec, model check and proof has to be checked on every change.
The layout is described in [docs/formal-base.md](../formal-base.md#layout).

### Consequences

* Good, because a failed model check or proof fails the build.
* Bad, because the build takes longer with every spec.

## Pros and Cons of the Options

### In the default targets, every module of the libraries

* Good, because every spec, model check and proof is checked on every build, also of a module that the root module does not import yet.
* Bad, because the build takes longer with every spec.

### Outside the default targets, checked in a separate step

* Good, because the default build is fast.
* Bad, because a change can pass the build while a model check or a proof fails.
