---
status: accepted
date: 2026-12-11
---

# Check the axioms of the formal base at the root of a project, and those of Kukw's own code in its tests

## Context and Problem Statement

[Decision 0005](0005-check-the-axioms-of-proofs-by-the-decided-formal-level.md) runs the check of axioms as `kukw check-axioms <module>...`.
The command imports the modules that it is given, with the search path of the Lake package that it is run in, so it is run with `lake exe` in the formal base, and a project names every module that its root modules do not import.
This repository also ran it on its own root package, the implementation and the tests of Kukw, and checked the source text of every Lean file for `sorry`, `admit` and `axiom` with a script, `scripts/check-sorry-axiom.py`, which required a `TODO` comment with an open Issue next to every `sorry`.

`kukw next-id` and `kukw check-links` are run at the root of a project, and read the formal base in the directory that `kukw.config.toml` sets ([decision 0012](0012-call-requirements-and-specs-the-formal-base-and-set-its-directory-in-kukw-config-toml.md)).
A built `kukw check-axioms` run at the root of a project cannot check its formal base.

How is `kukw check-axioms` run, which declarations does it check, and how does this repository check the axioms of its own implementation and tests?

## Decision Drivers

* The `kukw` commands are for the users of Kukw as a product: they check the formal base of a project, and assume nothing that holds only for Kukw, such as an implementation in Lean.
* Every `kukw` command that reads the formal base is run the same way: at the root of the project, reading the formal base where `kukw.config.toml` sets it.
* A project does not list its modules for a check.
* Kukw's own implementation and tests are still checked for axioms on every pull request, including a `sorry` that a tactic adds and that the source text does not show.

## Considered Options

How `kukw check-axioms` is run:

* At the root of the project, without arguments, reading the modules that the root modules of the formal base import
* At the root of the project, reading every module in the directories of the libraries of the formal base
* With the names of the modules, as before

How this repository checks the axioms of its own implementation and tests:

* With its tests, in a module that imports every module of the package
* With `kukw check-axioms` on the root package, and the script that reads the source text, as before

## Decision Outcome

Chosen options: "At the root of the project, without arguments, reading the modules that the root modules of the formal base import" and "With its tests, in a module that imports every module of the package", because `kukw check-axioms` is then run and reads the formal base as the other commands do, a project lists nothing, and the `kukw` commands stay a product for the formal base of any project, while Kukw's own code is checked from what Lean records, as the formal base is.

* `kukw check-axioms` takes no arguments. Run at the root of a project, it reads the root modules `Requirements` and `Specs` of the formal base in the directory that `kukw.config.toml` sets, `Specs` only when `Specs.lean` exists there, and the modules that they import, as they were last built, as `kukw check-links` does.
* It checks the declarations of the modules `Requirements` and `Specs` and of the modules whose names start with `Requirements.` or `Specs.`, not those of Kukw, Veil or other dependencies. A module that the root modules do not import is not checked ([#54](https://github.com/Double-oxygeN/kukw/issues/54)).
* Which axioms a checked declaration may depend on, and how the proofs of a requirement to be proved are checked, stay as decision 0005 and [decision 0009](0009-link-specs-and-tests-to-named-acceptance-criteria.md) decide.
* In this repository, the tests (`lake test`) check that no declaration of the implementation depends on an axiom other than Lean's standard ones, `sorryAx` included, and that no declaration of the tests depends on such an axiom either, except `sorryAx` in the declarations made to test the check of `sorryAx`. The module of the tests that does this imports every module of the implementation and the tests, and fails when one is missing. The `kukw` command is kept in the library, which this module can import, and `Main.lean` only runs it.
* The script that reads the source text, and the tracking of every `sorry` and `admit` with a `TODO` comment, are removed. A `sorry` in the proofs of a requirement below "proved" is allowed by decision 0005, and is no longer tracked.

This replaces part of decision 0005, which stays accepted for the rest: `kukw check-axioms` no longer takes the modules to check, and a project does not name the modules that its root modules do not import.

### Consequences

* Good, because `kukw check-axioms` is run like `kukw next-id` and `kukw check-links`, and reads the formal base that `kukw.config.toml` sets.
* Good, because a project does not list its modules, and a new module is checked as soon as a root module imports it.
* Good, because the axioms of Kukw's own code are found from what Lean records, so a `sorry` that a tactic or a command adds is found, as in the formal base, and the check runs with the tests.
* Bad, because a module of the formal base that the root modules do not import is built by `lake build`, but not checked, until [#54](https://github.com/Double-oxygeN/kukw/issues/54) reports it.
* Bad, because a `sorry` left in the proofs of a requirement below "proved" no longer names the Issue that completes it.
* Bad, because the module of the tests that checks the axioms lists every module of the package, and is changed when a module is added.

### Confirmation

`scripts/test-check-axioms.py` runs `kukw check-axioms` at the root of fictional projects, and `scripts/test-formal-dir.py` runs it with a formal base that `kukw.config.toml` sets. The CI runs `kukw check-axioms` at the root of this repository. `KukwTest/Axioms.lean` checks the axioms of the implementation and the tests when `lake test` builds it.

## Pros and Cons of the Options

### At the root of the project, without arguments, reading the modules that the root modules of the formal base import

* Good, because it reads the same modules as `kukw check-links`, and finds the formal base in the same way.
* Bad, because a module that the root modules do not import is not checked.

### At the root of the project, reading every module in the directories of the libraries of the formal base

* Good, because every module that `lake build` builds is checked.
* Bad, because which modules a library has is set in its Lake configuration, such as its globs, which Kukw would have to read, and the other commands read only the modules that the root modules import.

### With the names of the modules, as before

* Good, because a project can check any module that it builds.
* Bad, because it is run in the formal base with `lake exe`, not at the root of the project like the other commands, and a project lists the modules that its root modules do not import.

### With its tests, in a module that imports every module of the package

* Good, because it needs no command of Kukw, and runs on every pull request with the tests.
* Good, because it reads the axioms that Lean records, so it finds what the source text does not show.
* Bad, because the module lists every module of the package.

### With `kukw check-axioms` on the root package, and the script that reads the source text, as before

* Good, because every `sorry` names the Issue that completes it.
* Bad, because the `kukw` command, a product for the formal base of a project, is used on Kukw's own code.
* Bad, because the script reads the source text, which does not show a `sorry` that a tactic adds.
