---
status: accepted
date: 2026-12-23
---

# Give a term no verification level

## Context and Problem Statement

Each acceptance criterion has a verification level, which says how strongly it is guaranteed and what must link to it.
The terms of 0082, "Define the terms of requirements in a glossary of Lean declarations", are linked to the definitions of the specs and to the implementation too.
Does a term have a verification level?
This was asked in [#99](https://github.com/Double-oxygeN/kukw/issues/99).

## Decision Drivers

* A level says how strongly a claim is guaranteed.
* Only a person can judge whether a definition of a spec and the code carry the meaning of a term.
* Terms and criteria have different roles.

## Considered Options

* No level: Kukw checks that the correspondence is there, and a person judges whether it is right
* A level, as for a criterion

## Decision Outcome

Chosen option: "No level: Kukw checks that the correspondence is there, and a person judges whether it is right", because a term gives a meaning and claims nothing that a test or a proof could show.
Behavior that is to be tested or proved is stated in a criterion, which may refer to the term.
What Kukw checks is decided in 0116, "Require a declaration for each term that a formalized criterion refers to", 0117, "Check that the propositions of a criterion use the declarations of its terms", and 0109, "Report a term that no criterion refers to", and how a person judges in 0087, "Judge a term on its own, and judge the criteria that refer to it again when its definition changes".

### Consequences

* Good, because terms and criteria do not overlap.
* Good, because a noun, for which no level fits, is a term like any other.
* Bad, because no machine finds a definition of a spec that does not mean what its term says.

## Pros and Cons of the Options

### No level: Kukw checks that the correspondence is there, and a person judges whether it is right

* Good, because nothing suggests a guarantee that only a person can give.
* Bad, because a claim about a term, such as that two definitions agree, needs a criterion of its own.

### A level, as for a criterion

* Good, because a term could require tests or proofs.
* Bad, because a term at `proved` would be a criterion in all but name.
