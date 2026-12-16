---
status: accepted
date: 2026-12-16
---

# Check the axioms of Kukw's own code in its tests

## Context and Problem Statement

`kukw check-axioms` checks the formal base of a project, and assumes nothing that holds only for Kukw, such as an implementation in Lean.
Kukw's own implementation and tests are written in Lean, and a `sorry` or an axiom that a tactic adds to them does not appear in the source text.
How are the axioms of Kukw's own implementation and tests checked?

## Decision Drivers

* The `kukw` commands are for the users of Kukw: they check the formal base of a project.
* Kukw's own implementation and tests are checked for axioms on every pull request, including a `sorry` that a tactic adds and that the source text does not show.

## Considered Options

* With its tests, in a module that imports every module of the package
* With `kukw check-axioms` on the package of the implementation, and a script that reads the source text

## Decision Outcome

Chosen option: "With its tests, in a module that imports every module of the package", because the axioms of Kukw's own code are then found from what Lean records, as in the formal base, while the `kukw` commands stay a product for the formal base of any project.
How the tests check it is stated in [CONTRIBUTING.md](../../CONTRIBUTING.md#rules-for-specs-and-proofs).

### Consequences

* Good, because a `sorry` that a tactic or a command adds is found, and the check runs with the tests.
* Bad, because the module of the tests that checks the axioms lists every module of the package, and is changed when a module is added.

## Pros and Cons of the Options

### With its tests, in a module that imports every module of the package

* Good, because it reads what Lean records, not the source text.
* Bad, because the module lists every module of the package.

### With `kukw check-axioms` on the package of the implementation, and a script that reads the source text

* Good, because one command checks both packages.
* Bad, because the command would have to read a package that is not a formal base, and the script misses what the source text does not show.
