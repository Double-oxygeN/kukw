---
status: accepted
date: 2026-12-29
---

# Let the implementation name only the declarations that it follows

## Context and Problem Statement

A requirement has two layers: its criteria state claims, and the terms of the glossary give the meaning of their words, as decided in 0082, "Define the terms of requirements in a glossary of Lean declarations".
A spec has the same two layers: theorems and properties state claims, and definitions give the meaning of what they use.
0104, "Link claims to criteria, types to terms, and code to definitions", decided what the specs, the tests and the implementation link to.
Its rules for the specs and the tests hold, and are kept here.
It also had the implementation name a criterion or a term after `implements`, beside the definition or the type after `follows`.
This goes back to the time before the glossary, when the implementation linked to requirements, and had three effects:

- For a criterion at `tested`, there was no measure for when enough code names it. In the worst case, all code that a test runs does. What shows that the criterion holds is the test, which runs the code.
- For a criterion at `modelChecked` or `proved`, the criteria were a selection that someone had made by hand. The definition after `follows` leads to all of them, through the propositions that use it, and to more than were named: of 91 comments that named a criterion at `proved`, 24 named the ones that their definitions lead to.
- A function that corresponds to one definition could name a term or a criterion, and not both.

What do the links of the specs, the tests and the implementation name?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A proof speaks only of the specs. What connects it to the code is the correspondence between a declaration and the code.
* It is clear when enough code is linked.
* A comment says nothing that can be found from the specs.
* A link of a spec or a test says which part of a requirement it is about.

## Considered Options

* The implementation names only the declarations that it follows
* The implementation names criteria and terms, and the declarations that it follows, only where the specs have a counterpart
* The implementation names a criterion or a term everywhere

## Decision Outcome

Chosen option: "The implementation names only the declarations that it follows", because this is the one thing that cannot be found from anything else.

- A comment of the implementation names after `follows` the types that a spec links to terms, and the definitions and actions that a criterion rests on. Its criteria and its terms are found from the specs.
- Code without a counterpart in the specs has no comment. That a criterion below `modelChecked` holds is shown by its tests, or, at `untested`, by looking at the system.
- What the code names does not depend on its form, such as whether it is a type or a function. Whether it corresponds to the declaration is judged by a person.
- A spec links to a criterion theorems, with their propositions, and declarations of a Veil model, inside that model. It links to a term the type that represents what the term names, in the module that declares the type. A link to a term needs no proof, because a term claims nothing (0085, "Give a term no verification level").
- Tests name criteria, and the claims of the specs that they check, as decided in 0110, "Name the claims that a test checks after a semicolon".
- Which declarations code can follow is decided in 0121, "Let code follow the definitions and the types that the propositions of any criterion use".

The links of specs are stated by `TRACE_001` and `TRACE_006`, and those of the implementation and the tests by `TRACE_004`, `TRACE_005` and `TRACE_007`.
What a comment names is described in [docs/trace-links.md](../trace-links.md#what-a-comment-names).
This record supersedes 0104.

### Consequences

* Good, because a comment stays right when a criterion or its level changes, as long as the declaration does.
* Good, because a comment has one form, and a function has one thing to correspond to.
* Good, because about half of the comments of the implementation of Kukw go: 110 of 227 stay.
* Bad, because no link leads from a criterion at `tested` to its code, or back. A reader gets there through the tests.
* Bad, because a definition that has nothing to do with the code is accepted when any criterion rests on it. Review finds it.
* Bad, because code without a link is not told from code that serves no requirement.

## Pros and Cons of the Options

### The implementation names only the declarations that it follows

* Good, because it asks for the counterpart of each piece of code, and for nothing else.
* Bad, because a reader needs Kukw, or the specs, to find the criteria.

### The implementation names criteria and terms, and the declarations that it follows, only where the specs have a counterpart

* Good, because the comment says which of the criteria that use a definition the code decides.
* Bad, because this selection is a judgment that nothing checks, and goes out of date.

### The implementation names a criterion or a term everywhere

* Good, because every criterion leads to code.
* Bad, because there is no measure for when enough code is linked, so that reviews keep finding comments that are missing.
