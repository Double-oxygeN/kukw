---
status: accepted
date: 2026-12-27
---

# Represent a term by one type in all specs

## Context and Problem Statement

0098, "Link claims to criteria and types to terms, never to a requirement alone", has a spec link to a term the type that represents what the term names.
Several specs may treat the same term, each in a form that fits its own claims.
In the specs that were looked at, two terms were linked to declarations of several specs: one spec kept only the kind of a thing, and another what proves it, although both spoke of the same thing.
The implementation then follows one of them, and has to judge in which of the meanings it implements the term, and nothing in the specs says that the two are the same.
May a term have several types?
This was asked in [#137](https://github.com/Double-oxygeN/kukw/issues/137).

## Decision Drivers

* The implementation of a term follows one meaning, and does not choose between several.
* That several specs speak of the same thing is seen in the specs.
* A term that stands for two things is found.

## Considered Options

* One type in all specs
* One type in each spec
* Any number of types

## Decision Outcome

Chosen option: "One type in all specs", because the specs then decide what the term means, and not the implementation.

- When several specs treat a term, the type is declared in a module that they import, and holds what each of them needs.
- A second link is an error, also when it names the same type, so that the rule is that a term has at most one link.
- A build finds a second link only where it sees the first one, so `kukw check-links`, which reads all specs, reports the others.
- When no single type fits, the term may stand for two things, and is split.

The rules are stated by `TRACE_006` and `TRACE_007`, and described in [docs/formal-base.md](../formal-base.md#glossary).

### Consequences

* Good, because every piece of code that treats a term follows the same type.
* Good, because what several specs say of a term is said of the same type, and can be compared.
* Bad, because a spec may carry a part of a type that its own claims do not use.
* Bad, because a change of the type reaches every spec that uses it.
* Bad, because two specs that do not see each other, such as behind an import that is not public, build with a link each, and the error is found only by `kukw check-links`.

## Pros and Cons of the Options

### One type in all specs

* Good, because what a term means is found in one place.
* Bad, because specs that were independent share a module.

### One type in each spec

* Good, because each spec has the form that fits its claims.
* Bad, because the implementation has to judge which one it follows, and nothing says that they agree.

### Any number of types

* Good, because nothing has to be checked.
* Bad, because the parts of one representation and several representations look the same.
