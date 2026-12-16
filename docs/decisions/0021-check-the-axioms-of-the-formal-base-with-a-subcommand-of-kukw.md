---
status: accepted
date: 2026-12-16
---

# Check the axioms of the formal base with a subcommand of `kukw`

## Context and Problem Statement

Kukw checks that no declaration of the formal base depends on an axiom other than Lean's standard ones and `sorryAx`, and that a requirement to be proved has complete proofs.
The check reads what Lean records about the declarations, so it needs the modules of the formal base to be built or to be built with it.
How is the check run?

## Decision Drivers

* Every target project runs the check the same way.
* A project does not add a module or a file only for the check.
* The check is cheap enough to run on every pull request.

## Considered Options

* A subcommand of the `kukw` command
* A Lean command, written in a module that imports the modules to check

## Decision Outcome

Chosen option: "A subcommand of the `kukw` command", because it is the same entry point in every project, and the other checks of Kukw use it too.
The command `kukw check-axioms` is stated by `CHECK_001`.

### Consequences

* Good, because every project runs the check with the same command.
* Bad, because the formal base has to be built before the check runs.

## Pros and Cons of the Options

### A subcommand of the `kukw` command

* Good, because it is the same entry point in every project.
* Bad, because the modules have to be built before it runs.

### A Lean command, written in a module that imports the modules to check

* Good, because it runs when the project is built.
* Bad, because every package needs a module that imports all of its modules only for the check.
