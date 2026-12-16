---
status: accepted
date: 2026-12-16
---

# Use the Lean module system in the formal base

## Context and Problem Statement

Veil runs `#model_check` compiled only in a file that uses Lean's module system (it starts with `module`), and falls back to a slower interpreter with a warning otherwise.
A file that uses the module system can import only files that use it too, so the requirements that specs import need it as well.
Do the files of the formal base use Lean's module system?

## Decision Drivers

* Model checks run fast enough to run on every build.
* A build has no warnings that are expected.

## Considered Options

* Every file of the formal base uses the module system
* No file of the formal base uses the module system

## Decision Outcome

Chosen option: "Every file of the formal base uses the module system", because Veil then runs model checks compiled, without a warning on every build.
What this means for the files of the formal base is described in [docs/formal-base.md](../formal-base.md#lean-module-system).

### Consequences

* Good, because model checks run compiled.
* Bad, because the module system adds rules to every Lean file of the formal base, such as marking what other modules use as `public`.

## Pros and Cons of the Options

### Every file of the formal base uses the module system

* Good, because model checks run compiled.
* Bad, because every file follows the rules of the module system.

### No file of the formal base uses the module system

* Good, because the files are simpler.
* Bad, because Veil then runs model checks in its slower interpreter and warns on every build.
