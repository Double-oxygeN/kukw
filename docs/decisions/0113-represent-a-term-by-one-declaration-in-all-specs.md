---
status: accepted
date: 2026-12-29
---

# Represent a term by one declaration in all specs

## Context and Problem Statement

0112, "Represent a term by a declaration of any kind but a claim", lets a spec link to a term more than types.
0099, "Represent a term by one type in all specs", had one type for each term, because the implementation would otherwise judge in which of several meanings it implements the term.
With actions and components of the state, a term can now be treated by several Veil models, each with a state of its own, which cannot share a declaration as two specs share a type.
May a term have several declarations?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* The implementation of a term follows one meaning, and does not choose between several.
* A term that stands for two things is found.

## Considered Options

* One declaration in all specs
* One declaration in each Veil model, and one outside of models
* Any number of declarations

## Decision Outcome

Chosen option: "One declaration in all specs", because the specs then decide what the term means, and a second model that uses the word shows whether it means the same.

- When several specs treat a term, its declaration is in a module that they import, and holds what each of them needs.
- When two models use a word in different ways, it stands for two concepts, and each gets a term of its own. For example, "loaded" in a warehouse is said of an item that is on one truck, and in delivery two drivers may hold an item while it is handed over.
- A second link is an error, also when it names the same declaration, so that the rule is that a term has at most one link.
- A build finds a second link only where it sees the first one, so `kukw check-links`, which reads all specs, reports the others.
- What to do when two models speak of the same concept is left open until there is a case.

The rules are stated by `TRACE_006` and `TRACE_007`, and described in [docs/formal-base.md](../formal-base.md#glossary).
This record supersedes 0099.

### Consequences

* Good, because every piece of code that treats a term follows the same declaration.
* Good, because a difference between two models is not hidden behind one word.
* Bad, because a spec may carry a part of a declaration that its own claims do not use.
* Bad, because two models that speak of the same concept cannot both be linked to it.
* Bad, because two specs that do not see each other, such as behind an import that is not public, build with a link each, and the error is found only by `kukw check-links`.

## Pros and Cons of the Options

### One declaration in all specs

* Good, because what a term means is found in one place.
* Bad, because specs that were independent share a module.

### One declaration in each Veil model, and one outside of models

* Good, because each model has the state that fits its claims.
* Bad, because the implementation has to judge which one it follows, and nothing says that they agree.

### Any number of declarations

* Good, because nothing has to be checked.
* Bad, because the parts of one representation and several representations look the same.
