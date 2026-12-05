---
status: accepted
date: 2026-12-05
---

# Align the Lean toolchain with the pinned Veil revision

## Context and Problem Statement

Kukw uses [Veil](https://github.com/verse-lab/veil) for model checking and Lean 4 for proofs.
Veil pins a specific Lean toolchain in its `lean-toolchain` file (at the time of writing, `leanprover/lean4:v4.35.0`), and a Lean package generally must use the same toolchain as its dependencies.
Which Lean toolchain should Kukw use, and how should it be upgraded?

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

* Kukw depends on a pinned Veil revision (a tag or a commit), never on a moving branch.
* Kukw's `lean-toolchain` is identical to the `lean-toolchain` of that Veil revision.
* Lean and Veil are upgraded together, in one pull request.

### Consequences

* Good, because the build is reproducible and Veil always builds.
* Bad, because Kukw may lag behind the latest Lean release.

### Confirmation

CI checks that `lean-toolchain` matches the toolchain of the Veil revision in `lake-manifest.json`. This check is added together with the Lean project scaffold in v0.1.

## Pros and Cons of the Options

### Use the toolchain of a pinned Veil revision

* Good, because the build is reproducible.
* Good, because upgrades are explicit pull requests.
* Bad, because new Lean features become available only after Veil supports them.

### Track the latest stable Lean release

* Good, because new Lean features are available immediately.
* Bad, because the build often breaks, since Veil cannot be built with a newer toolchain until it is updated.

### Vendor Veil

* Good, because Kukw controls when and how Veil changes.
* Bad, because maintaining a fork is costly and diverges from upstream.

## More Information

Revisit this decision if Kukw's needs diverge from Veil's release cycle.
