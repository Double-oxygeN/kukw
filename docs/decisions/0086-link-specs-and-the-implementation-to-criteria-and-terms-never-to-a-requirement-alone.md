---
status: accepted
date: 2026-12-23
---

# Link specs and the implementation to criteria and terms, never to a requirement alone

## Context and Problem Statement

0016, "Link specs and tests to acceptance criteria, never to a requirement alone", had every link of a spec or a test name a criterion, and left the implementation linked to requirements.
0082, "Define the terms of requirements in a glossary of Lean declarations", adds terms, whose meaning is carried by definitions of specs and by code.
Some terms have no definition in a spec, such as a formal base that is not built, and are carried by code alone.
A link of the implementation to a requirement does not say which part of the requirement the code implements.
The following was found by reading the 148 `implements` comments of an implementation:

- About 65 stand above code that decides what something is, and could name a term. At least 63 stand above code that does something, and could not.
- Of these 63, 17 name a requirement none of whose criteria the code decides, or leave out one whose criterion it decides. The check of the comments finds neither, because each ID exists.
- Matched against criteria, 38 of the 63 have one to three. Those with many are either shared by commands whose requirements repeat the same criteria, or do several things in one function.
- `follows` leads from 16 of the 63 to a criterion of their requirement, through the spec.

What do the links of the specs, the tests and the implementation name?
This was asked in [#99](https://github.com/Double-oxygeN/kukw/issues/99).

## Decision Drivers

* A link says which part of a requirement it is about, so that a change is reviewed there and not at the whole requirement.
* Everything that carries the meaning of a term is found from the term, also when only code carries it.
* What is missing is found by a machine: a definition that carries a term and that no code follows, and a criterion that no code implements.
* Review compares one claim, stated in one criterion, with what formalizes, tests or implements it.

## Considered Options

* Specs and the implementation name criteria or terms, and tests name criteria
* As above, but the implementation names requirements where no term fits
* As above, but the implementation reaches criteria and terms only through the spec definitions that it follows
* Specs, tests and the implementation may name a requirement alone

## Decision Outcome

Chosen option: "Specs and the implementation name criteria or terms, and tests name criteria", because it is the only option in which every link says what it is about.

- A spec links to a term the declarations that carry its meaning, definitions included.
- Code that carries the meaning of a term names the term, and code that decides a behavior names the criterion that states it. Code that only passes work on to other code needs no link.
- When code would name many criteria, what fits is chosen case by case: naming the criteria, naming a term, splitting the code, or stating a behavior that several requirements repeat only once. No number of criteria is a limit.
- Kukw reports each spec definition linked to a term that no `kukw:` comment names after `follows`, and each criterion that no implementation is linked to.
- A criterion refers to terms, and the proposition that formalizes the criterion uses the definitions that carry these terms. So a requirement and its spec have the same two layers, and a comment of the implementation stays in one of them: it names terms and follows the definitions linked to them, or it names criteria and follows the theorems, the properties or the other declarations linked to them. It does not name both. Code that does both is split, or calls the code of the term.
- Kukw reports as an error a comment that names both a criterion and a term, and one that follows a declaration that is linked to nothing that the comment names.
- As 0016 said, the criteria cover the statement of the requirement, so a link to a requirement alone adds nothing.

The links are stated by `TRACE_001` and `TRACE_004`, which the requirement of [#123](https://github.com/Double-oxygeN/kukw/issues/123) changes.
What a comment names is described in [docs/trace-links.md](../trace-links.md#what-a-comment-names).
This record supersedes 0016.

### Consequences

* Good, because a change to code asks only for the judgments of the criteria or the terms that it names, and of any other criterion that a declaration that it follows is linked to. 0076, "Judge the artifacts of each criterion together, with a fingerprint of each", counted it as a drawback that a change to code reaches every criterion of its requirement.
* Good, because the definitions of several specs that carry one term, and the code that decides it, are shown side by side.
* Good, because code that matches no criterion shows either a link that is not needed or a behavior that no criterion states.
* Bad, because whether a link names the right criterion is still judged by a person.
* Bad, because the form of the `kukw:` comments changes, and every link of an implementation to a requirement has to be replaced.
* Bad, because code that names a criterion has followed definitions that are linked to nothing so far. Such a definition needs a link to a term, or to the criterion where the verification level of the criterion allows it, or the code follows the theorem or the property instead.
* Bad, because code shared by several commands names several criteria as long as their requirements repeat a behavior.
* Bad, because the report of criteria without an implementation covers a project only once its links are complete.

## Pros and Cons of the Options

### Specs and the implementation name criteria or terms, and tests name criteria

* Good, because specs, tests and the implementation follow one principle.
* Bad, because naming criteria takes more care than naming a requirement.

### As above, but the implementation names requirements where no term fits

* Good, because fewer links change.
* Bad, because the links that are left still do not say which part they are about, and a wrong one is not found.

### As above, but the implementation reaches criteria and terms only through the spec definitions that it follows

* Good, because the form of the comments stays as it is.
* Bad, because criteria at `tested`, and terms without a definition in a spec, are mostly not reached.

### Specs, tests and the implementation may name a requirement alone

* Good, because a link can be written before its criterion is found.
* Bad, because such a link does not say which part of the requirement it is about.
