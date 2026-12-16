---
status: accepted
date: 2026-12-16
---

# Link specs to acceptance criteria with a command that Lean checks

## Context and Problem Statement

Every artifact links back to the requirement it serves ([principle 5](../vision.md#5-traceability)).
Specs import the requirements, so a link from a spec can be a reference to a declaration.
A Veil model declares its properties and actions as Lean declarations, but its syntax gives properties no place for a doc comment or an attribute, while Lean commands, including those that a library defines, can be written inside the model.
How does a spec link to the acceptance criteria that it formalizes?

## Decision Drivers

* A link is checked by machine where it can be.
* A link is written next to the artifact it belongs to, so that it moves with the artifact.
* Kukw can read the links, to find the specs and the proofs of a requirement.

## Considered Options

* A command, written after the declarations it names
* A comment, as in the code of the implementation and the tests
* A mapping file

## Decision Outcome

Chosen option: "A command, written after the declarations it names", because Lean then resolves the criterion and the declarations when the spec is built, and the command can record the links in the environment for Kukw to read.
The command `formalizes` is stated by `TRACE_001`, and the proofs that Kukw finds from its links by `TRACE_002`.

### Consequences

* Good, because a link to a criterion or a declaration that does not exist fails the build, so CI catches it.
* Good, because the links go to properties and theorems, so it is visible which part of a spec formalizes which criterion.
* Bad, because the links of specs and of code have two forms, so Kukw reads links from the Lean environment for specs and from the source text for code.
* Bad, because the name of the command becomes a keyword in every file that imports it.

## Pros and Cons of the Options

### A command, written after the declarations it names

* Good, because Lean checks the links of specs.
* Bad, because it is a second form beside the comments of code.

### A comment, as in the code of the implementation and the tests

* Good, because there is one form for every artifact.
* Bad, because Lean does not check the links of specs, although it could.

### A mapping file

* Good, because the specs are not changed.
* Bad, because the file and the specs drift apart when a declaration is renamed or moved, and the link is not visible where the spec is read.
