---
status: accepted
date: 2026-12-24
---

# Link claims to criteria and definitions to terms, never to a requirement alone

## Context and Problem Statement

A requirement has two layers: its criteria state claims, and the terms of the glossary that they refer to give the meaning of their words, as decided in 0082, "Define the terms of requirements in a glossary of Lean declarations".
A spec has the same two layers: theorems and properties state claims, and definitions give the meaning of what they use.
0086, "Link specs and the implementation to criteria and terms, never to a requirement alone", had specs and the implementation name criteria or terms, and tests name criteria.
It let a definition of a spec be linked to a criterion too, where the verification level of the criterion allows it.
When the links of specs to terms were clarified, in [#126](https://github.com/Double-oxygeN/kukw/issues/126), the question came up whether that is still needed, now that a definition can be linked to a term.
For the implementation, 0086 rested on reading the 148 `implements` comments of an implementation, which named requirements:

- About 65 stood above code that decides what something is, and could name a term. At least 63 stood above code that does something, and could not.
- Of these 63, 17 named a requirement none of whose criteria the code decides, or left out one whose criterion it decides. The check of the comments found neither, because each ID exists.
- Matched against criteria, 38 of the 63 had one to three. Those with many were either shared by commands whose requirements repeated the same criteria, or did several things in one function.
- `follows` led from 16 of the 63 to a criterion of their requirement, through the spec.

Some terms have no definition in a spec, such as a formal base that is not built, and are carried by code alone.

What do the links of the specs, the tests and the implementation name, and which declarations of a spec are linked to which?

## Decision Drivers

* A link says which part of a requirement it is about, so that a change is reviewed there and not at the whole requirement.
* Everything that carries the meaning of a term is found from the term, also when only code carries it.
* What is missing is found by a machine: a definition that carries a term and that no code follows, and a criterion that no code implements.
* Review compares one claim, stated in one criterion, with what formalizes, tests or implements it.
* Whether a declaration is linked to a criterion or to a term does not depend on the verification level of a criterion, which may change.

## Considered Options

* Criteria are linked to claims and to declarations of Veil models, and definitions to terms only
* As above, but a definition may also be linked to a criterion below `modelChecked`
* As the first, but the implementation names requirements where no term fits
* As the first, but the implementation reaches criteria and terms only through the spec definitions that it follows
* Specs, tests and the implementation may name a requirement alone

## Decision Outcome

Chosen option: "Criteria are linked to claims and to declarations of Veil models, and definitions to terms only", because the specs then have the same two layers as the requirements, at every verification level.

- A spec links to a criterion theorems, with their propositions, and declarations of a Veil model, inside that model. The other declarations of a model, such as its actions, belong here beside its properties, because the condition of a criterion may be in them (0071, "Link to a criterion at modelChecked only declarations of Veil models inside their models").
- A spec links to a term the declarations that carry its meaning: definitions, types, constructors, and declarations of a Veil model such as actions and ghost relations. A theorem, or a property or a trusted invariant of a Veil model, is not linked to a term, because a term claims nothing (0085, "Give a term no verification level").
- A definition that fits no term is linked to nothing, or gets a term of its own.
- Tests name criteria. The implementation names criteria or terms: code that carries the meaning of a term names the term, and code that decides a behavior names the criterion that states it. Code that only passes work on to other code needs no link.
- When code would name many criteria, what fits is chosen case by case: naming the criteria, naming a term, splitting the code, or stating a behavior that several requirements repeat only once. No number of criteria is a limit.
- A comment of the implementation stays in one layer: it names terms and follows the declarations linked to them, or it names criteria and follows the theorems, the properties or the other declarations linked to them. Code that does both is split, or calls the code of the term.
- Kukw reports each spec definition linked to a term that no `kukw:` comment names after `follows`, each criterion that no implementation is linked to, a comment that names both a criterion and a term, and one that follows a declaration that is linked to nothing that the comment names.
- The criteria cover the statement of the requirement, so a link to a requirement alone adds nothing.

A link of a spec that is wrong at every level, such as one of a definition to a criterion, is an error when the spec is built.
Both kinds of link are written with the one command of 0043, "Link every kind of declaration of a spec with one command".

The links of specs are stated by `TRACE_001` and `TRACE_006`, and those of the implementation and the tests by `TRACE_004` and `TRACE_005`, which the requirement of [#127](https://github.com/Double-oxygeN/kukw/issues/127) changes.
What a comment names is described in [docs/trace-links.md](../trace-links.md#what-a-comment-names).
This record supersedes 0086.

### Consequences

* Good, because a change to code asks only for the judgments of the criteria or the terms that it names, and of any other criterion that a declaration that it follows is linked to.
* Good, because the definitions of several specs that carry one term, and the code that decides it, are shown side by side.
* Good, because code that matches no criterion shows either a link that is not needed or a behavior that no criterion states.
* Good, because a definition stays linked to the same term when the level of a criterion changes. A theorem or a declaration of a Veil model stays linked to its criterion only as far as the new level allows it.
* Bad, because a definition that helps to read a criterion, and that carries no term, cannot be linked to it.
* Bad, because a declaration of a Veil model is linked to a criterion only inside its model, also where the level of the criterion asks for no proof.
* Bad, because whether a link names the right criterion or term is still judged by a person.
* Bad, because the form of the `kukw:` comments changes, and every link of an implementation to a requirement has to be replaced.
* Bad, because the report of criteria without an implementation covers a project only once its links are complete.

## Pros and Cons of the Options

### Criteria are linked to claims and to declarations of Veil models, and definitions to terms only

* Good, because every link says what it is about, and a reader knows from the link what the declaration is for.
* Bad, because a definition that code follows may need a term that no criterion refers to yet.

### As above, but a definition may also be linked to a criterion below `modelChecked`

* Good, because a definition can be linked where no term fits.
* Bad, because the same definition may be linked in two ways, and which one is right is a matter of taste.
* Bad, because such a link becomes wrong when the level of the criterion is raised.

### As the first, but the implementation names requirements where no term fits

* Good, because fewer links change.
* Bad, because the links that are left still do not say which part they are about, and a wrong one is not found.

### As the first, but the implementation reaches criteria and terms only through the spec definitions that it follows

* Good, because the form of the comments stays as it is.
* Bad, because criteria at `tested`, and terms without a definition in a spec, are mostly not reached.

### Specs, tests and the implementation may name a requirement alone

* Good, because a link can be written before its criterion is found.
* Bad, because such a link does not say which part of the requirement it is about.
