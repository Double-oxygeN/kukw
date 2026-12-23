---
status: accepted
date: 2026-12-23
---

# Word the definition of a term as what a user observes

## Context and Problem Statement

A term of 0082, "Define the terms that requirements share in a glossary of Lean declarations", has a definition, and links to the spec definitions and the code that carry its meaning.
How is the definition worded?
This was asked in [#99](https://github.com/Double-oxygeN/kukw/issues/99).

## Decision Drivers

* The glossary does not bring the internals of the implementation into the requirements.
* The definition changes only when the meaning changes, because a change asks for every criterion that refers to the term to be judged again.

## Considered Options

* As what a user of the system observes
* With the internals of the specs or the implementation where they are more exact

## Decision Outcome

Chosen option: "As what a user of the system observes", because the links already show the internals, and a definition without them stays when only the internals change.
This is described in [docs/formal-base.md](../formal-base.md#glossary).

### Consequences

* Good, because a change to the implementation does not change the definition.
* Bad, because whether the linked definitions and the code are what the words mean is left to the judgment of a person.

## Pros and Cons of the Options

### As what a user of the system observes

* Good, because a reader needs to know neither the specs nor the implementation.
* Bad, because words are less exact than a name of the code.

### With the internals of the specs or the implementation where they are more exact

* Good, because the correspondence is stated in the definition itself.
* Bad, because each change to the internals changes the definition, and the criteria that refer to it are judged again.
