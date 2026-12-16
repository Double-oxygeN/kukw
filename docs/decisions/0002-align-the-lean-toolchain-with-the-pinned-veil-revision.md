---
status: accepted
date: 2026-12-16
---

# Align the Lean toolchain with the pinned Veil revision

## Context and Problem Statement

Kukw uses [Veil](https://github.com/verse-lab/veil) for model checking and Lean 4 for proofs.
Veil pins a specific Lean toolchain in its `lean-toolchain` file, and a Lean package generally must use the same toolchain as its dependencies.
Which Lean toolchain does Kukw use, and how is it upgraded?

## Decision Drivers

* The build must be reproducible.
* Veil must build with Kukw's toolchain.
* Upgrades should be deliberate and reviewable.

## Considered Options

* Use the toolchain of a pinned Veil revision
* Track the latest stable Lean release
* Vendor Veil

## Decision Outcome

Chosen option: "Use the toolchain of a pinned Veil revision", because it is the only option that keeps the build reproducible without maintaining a fork of Veil.
Kukw depends on a pinned Veil revision, never on a moving branch, its `lean-toolchain` is that of the revision, and Lean and Veil are upgraded together, as [CONTRIBUTING.md](../../CONTRIBUTING.md#coding-conventions) states.

### Consequences

* Good, because the build is reproducible and Veil always builds.
* Bad, because new Lean features become available to Kukw only after Veil supports them.

## Pros and Cons of the Options

### Use the toolchain of a pinned Veil revision

* Good, because the build is reproducible.
* Good, because upgrades are explicit pull requests.
* Bad, because Kukw may lag behind the latest Lean release.

### Track the latest stable Lean release

* Good, because new Lean features are available immediately.
* Bad, because the build often breaks, since Veil cannot be built with a newer toolchain until it is updated.

### Vendor Veil

* Good, because Kukw controls when and how Veil changes.
* Bad, because maintaining a fork is costly and diverges from upstream.

## More Information

This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit).
