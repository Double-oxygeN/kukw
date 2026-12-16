---
status: accepted
date: 2026-12-16
---

# Link the implementation and the tests with line comments

## Context and Problem Statement

The implementation and the tests of a project link to the requirements they serve.
They do not import the requirements: the formal base is a package of its own, and the code of a project may be written in any language.
How do the implementation and the tests link to requirements and acceptance criteria?

## Decision Drivers

* The form carries over to code in any language, so that Kukw reads links the same way in every project.
* A link is written next to the artifact it belongs to, so that it moves with the artifact when it is renamed or moved.
* A test written as a command, such as `#guard`, can be linked.
* Kukw can read the links.

## Considered Options

* A line comment of its own, with the marker `kukw:`, directly above the artifact
* A tag in the doc comment, such as `@implements CORE_001`
* An attribute, such as `@[implements CORE_001]`
* A mapping file

## Decision Outcome

Chosen option: "A line comment of its own, with the marker `kukw:`, directly above the artifact", because it needs nothing from Kukw, can be written in any language that has line comments, and also stands above a test that is a command.
Where a comment stands is described in [docs/trace-links.md](../trace-links.md#placement); the form of the comments is stated by `TRACE_004`, their check by `TRACE_005`, and the files that Kukw reads by `PROJ_002`.

### Consequences

* Good, because the comment form can be written in any language that has line comments.
* Good, because every link is written next to its artifact.
* Bad, because the links are not checked when the code is built, but only when Kukw reads the source text.
* Neutral, because each comment links one declaration or command, so a test module with many checks of the same criterion repeats the comment.

## Pros and Cons of the Options

### A line comment of its own, with the marker `kukw:`, directly above the artifact

* Good, because it works in any language and above any declaration or command.
* Bad, because only a tool that reads the source text can check it.

### A tag in the doc comment, such as `@implements CORE_001`

* Good, because the link stays with the documentation of the declaration.
* Bad, because tests written as commands have no doc comment.

### An attribute, such as `@[implements CORE_001]`

* Good, because Kukw could read the links of Lean code from the Lean environment.
* Bad, because the implementation and the tests cannot import the requirements, so the attribute stores the ID as a name that Lean does not check either.
* Bad, because tests written as commands take no attributes, and the form exists only in Lean.

### A mapping file

* Good, because the code is not changed.
* Bad, because the file and the code drift apart when code is renamed or moved, and the link is not visible where the artifact is read or changed.

## More Information

This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit).
