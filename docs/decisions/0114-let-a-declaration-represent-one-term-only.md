---
status: accepted
date: 2026-12-29
---

# Let a declaration represent one term only

## Context and Problem Statement

0113, "Represent a term by one declaration in all specs", gives each term one declaration.
Nothing says whether two terms may have the same one.
Code names only the declaration that it follows (0107, "Let the implementation name only the declarations that it follows"), so which of the two terms it treats could not be told.
May two terms be linked to one declaration?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* The term that a piece of code treats is found from the specs.
* Two words for one thing, and one word for two, are found.

## Considered Options

* It is an error
* It is allowed

## Decision Outcome

Chosen option: "It is an error", because two words with one declaration either mean the same, and are one term, or do not, and then the spec does not show the difference.

A declaration is linked in the module that declares it, so the build of this module finds every such link.
The rule is stated by `TRACE_006`, and described in [docs/formal-base.md](../formal-base.md#glossary).

### Consequences

* Good, because a term and its declaration lead to each other, in both directions.
* Bad, because a second name has to be declared where two terms mean nearly the same.

## Pros and Cons of the Options

### It is an error

* Good, because the question whether the words mean the same is asked when the second link is written.

### It is allowed

* Good, because words that people use for the same thing can all stay in the glossary.
* Bad, because the code and the judgments of the two terms cannot be told apart.
