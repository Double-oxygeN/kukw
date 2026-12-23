---
status: accepted
date: 2026-12-23
---

# Write the definition of a term as a string that can refer to other terms

## Context and Problem Statement

A term of 0082, "Define the terms of requirements in a glossary of Lean declarations", has a definition, a reference name and optionally a display name.
A requirement and an acceptance criterion state what they mean in a doc comment, and a criterion gives its pattern in strings.
How is the definition of a term written, and can it refer to other terms?
This was asked in [#123](https://github.com/Double-oxygeN/kukw/issues/123).

## Decision Drivers

* A term that a definition uses means the same there as in a criterion.
* A reference to a term that does not exist is found by a machine.
* A term has one text to keep.

## Considered Options

* A string, in which the definition can refer to other terms
* A doc comment
* A doc comment that summarizes the term, and a string that defines it

## Decision Outcome

Chosen option: "A string, in which the definition can refer to other terms", because Lean then resolves the references in a definition as it does those in a criterion, and there is one text for each term.
A term comes before the definitions and the criteria that refer to it, so definitions do not refer to each other in a circle.
The declaration is stated by `REQ_007`, and described in [docs/formal-base.md](../formal-base.md#glossary).

### Consequences

* Good, because a definition builds on other terms instead of writing them out.
* Good, because the doc comment that an editor shows for a term is made from its definition.
* Bad, because a change to a definition can change the meaning of a criterion that refers to the term only through another term.
* Bad, because a term is declared in another form than a requirement area, whose description is a doc comment.

## Pros and Cons of the Options

### A string, in which the definition can refer to other terms

* Good, because one syntax for references serves criteria and definitions.
* Bad, because the order of the terms in the glossary is not free.

### A doc comment

* Good, because it is written like the description of a requirement area.
* Bad, because a reference in a doc comment is not resolved.

### A doc comment that summarizes the term, and a string that defines it

* Good, because a term has the same form as a criterion.
* Bad, because each term has two texts that can drift apart.
