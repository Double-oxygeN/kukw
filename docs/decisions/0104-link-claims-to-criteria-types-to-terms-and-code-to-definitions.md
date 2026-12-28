---
status: accepted
date: 2026-12-28
---

# Link claims to criteria, types to terms, and code to definitions

## Context and Problem Statement

A requirement has two layers: its criteria state claims, and the terms of the glossary that they refer to give the meaning of their words, as decided in 0082, "Define the terms of requirements in a glossary of Lean declarations".
A spec has the same two layers: theorems and properties state claims, and definitions give the meaning of what they use.
0098, "Link claims to criteria and types to terms, never to a requirement alone", decided what the specs, the tests and the implementation link to.
Its rules for the specs and the tests hold, and are kept here.
It also had code that implements a criterion name after `follows` the theorems or the properties that formalize the criterion, because a definition that is not a type is linked to nothing.
In the 75 comments that did so, this had two effects:

- A reader who compared the code with the spec first had to find its counterpart, a definition, in the propositions of the theorems. For 74 of the 75, there was one, or an action of a Veil model.
- The theorems told the reader little that the criterion does not lead to. For 34 of 40 comments that were looked at, each of them was one whose proposition names the counterpart.

What do the links of the specs, the tests and the implementation name, and which declarations of a spec are linked to which?
This was asked in [#137](https://github.com/Double-oxygeN/kukw/issues/137), and again for the implementation in [#153](https://github.com/Double-oxygeN/kukw/issues/153).

## Decision Drivers

* A link says which part of a requirement it is about, so that a change is reviewed there and not at the whole requirement.
* A link to a term says what represents the thing that the term names, and which values are meant, without a reader having to guess.
* What is missing is found by a machine: a type that represents a term and that no code follows, and a criterion that no code implements.
* Review compares one claim, stated in one criterion, with what formalizes, tests or implements it, and the code with its counterpart in the specs.
* Whether a declaration is linked to a criterion or to a term does not depend on the verification level of a criterion, which may change.

## Considered Options

* Claims and declarations of Veil models are linked to criteria, and only types to terms, and code names the definitions that it corresponds to
* As above, but code names the claims that formalize its criteria
* As above, but code names both, with a word of its own for the definitions
* As above, but any definition may be linked to a term
* As above, but a link to a term states a type as an expression after `as`, over the declarations that it names
* A link to a term states a condition that decides what the term applies to
* Specs, tests and the implementation may name a requirement alone

## Decision Outcome

Chosen option: "Claims and declarations of Veil models are linked to criteria, and only types to terms, and code names the definitions that it corresponds to", because a type says both what represents a thing and which values are meant, and needs no syntax of its own, and because the counterpart of code is what review compares it with, and cannot be found from anything else.

- A spec links to a criterion theorems, with their propositions, and declarations of a Veil model, inside that model. The other declarations of a model, such as its actions, belong here beside its properties, because the condition of a criterion may be in them (0071, "Link to a criterion at modelChecked only declarations of Veil models inside their models").
- A spec links to a term the type that represents what the term names. Where only some values are meant, the spec defines a type with the constraint. In a Veil model, a `ghost function` gives a type that may speak of the state. How many types a term has is decided in 0099, "Represent a term by one type in all specs".
- A link to a term needs no proof, such as one that a value satisfies the constraint, because a term claims nothing (0085, "Give a term no verification level").
- A type is linked in the module that declares it, because its text, which is shown for review, is recorded when that module is built (0064, "Show a formal definition as the spec writes it").
- Tests name criteria. The implementation names criteria or terms: code that treats what a term names names the term, and code that decides a behavior names the criterion that states it. Code that only passes work on to other code needs no link.
- When code would name many criteria, what fits is chosen case by case: naming the criteria, naming a term, splitting the code, or stating a behavior that several requirements repeat only once. No number of criteria is a limit.
- A comment of the implementation stays in one layer: it names terms and follows the types linked to them, or it names criteria and follows definitions, or actions of a Veil model, and no theorem and no property. Which definitions a criterion lets it follow is decided in 0105, "Let code follow the definitions that the propositions of its criteria use", and whether it has to follow one in 0106, "Require a definition to follow where a criterion is formalized". Code that does both is split, or calls the code of the term.
- Kukw reports each type linked to a term that no `kukw:` comment names after `follows`, each criterion that no implementation is linked to, a comment that names both a criterion and a term, and one that follows anything else than these.
- The criteria cover the statement of the requirement, so a link to a requirement alone adds nothing.

A link of a spec that is wrong at every level, such as one of a definition to a criterion or of a function to a term, is an error when the spec is built.
Both kinds of link are written with the one command of 0043, "Link every kind of declaration of a spec with one command".

The links of specs are stated by `TRACE_001` and `TRACE_006`, and those of the implementation and the tests by `TRACE_004`, `TRACE_005` and `TRACE_007`.
What a link to a term shows is described in [docs/formal-base.md](../formal-base.md#links-to-terms), and what a comment names in [docs/trace-links.md](../trace-links.md#what-a-comment-names).
This record supersedes 0098.

### Consequences

* Good, because a reader sees from the link of a term what represents it and which of its values are meant.
* Good, because a declaration that has nothing to do with a term, such as a function on numbers, is mostly not a type, and is rejected.
* Good, because `follows` names what something is or does, and `checks` what holds of it, so that the two words are told apart by what they name.
* Good, because a change to code asks only for the judgments of the criteria or the terms that it names.
* Good, because code that matches no criterion shows either a link that is not needed or a behavior that no criterion states.
* Good, because a type stays linked to the same term when the level of a criterion changes.
* Bad, because a spec defines a type also where its propositions use only the function or the relation of its constraint. Whether they agree with the type is judged in review.
* Bad, because a declaration of a Veil model is linked to a criterion only inside its model, also where the level of the criterion asks for no proof.
* Bad, because whether a link names the right criterion or term, and whether the type is adequate, is still judged by a person.

## Pros and Cons of the Options

### Claims and declarations of Veil models are linked to criteria, and only types to terms, and code names the definitions that it corresponds to

* Good, because every link says what it is about, and a reader knows from the link what the declaration is for.
* Good, because the link has the form that it had, and Lean checks the type when it is declared.
* Bad, because a type has to be named for each term, also when nothing else uses the name.

### As above, but code names the claims that formalize its criteria

* Good, because every name after `follows` is linked to the criterion, so that the check needs nothing else.
* Bad, because the counterpart of the code is named nowhere, and equal names do not find it: 29 of 75 functions had no definition of the same name.

### As above, but code names both, with a word of its own for the definitions

* Good, because nothing is lost.
* Bad, because the form of the comment changes, and comments that were up to 368 characters long get longer, for claims that the criterion leads to.

### As above, but any definition may be linked to a term

* Good, because a spec needs no definition that only the link uses.
* Bad, because the link does not say what the thing is, or how several declarations belong together.

### As above, but a link to a term states a type as an expression after `as`, over the declarations that it names

* Good, because the type needs no name.
* Bad, because it has to be decided and checked how the names after `with` relate to the expression, and which of them the implementation follows.
* Bad, because Kukw has to have Veil read an expression that speaks of the state of a model.

### A link to a term states a condition that decides what the term applies to

* Good, because the condition is checked by its form alone.
* Bad, because a link to a term does not mean that something can be decided to be what the term names, and a type such as one for a time cannot be linked with it.

### Specs, tests and the implementation may name a requirement alone

* Good, because a link can be written before its criterion is found.
* Bad, because such a link does not say which part of the requirement it is about.
