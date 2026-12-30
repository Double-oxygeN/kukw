---
status: accepted
date: 2026-12-29
---

# Represent a term by a declaration of any kind but a claim

## Context and Problem Statement

0107, "Let the implementation name only the declarations that it follows", has a spec link to a term the type that represents what the term names.
A term can also name what is said of something, such as "in use", or something that happens, such as "ship" in a warehouse.
A type does not fit these: "in use" was represented by the type of the IDs in use, so that a proposition said `¬ ∃ i : UsedId, i.1 = (a, n)`, and the action that the criteria of `REQ_001` are about could represent no term.
What kinds of declarations represent a term?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A criterion, a proposition and the code speak of the same thing under one name.
* The words of a proposition can become terms, whatever kind of declaration they are.
* What a term means and what is claimed of it stay apart.

## Considered Options

* A declaration of any kind but a claim
* A type only
* A type, a predicate or an action, but no component of the state of a Veil model
* A declaration of any kind

## Decision Outcome

Chosen option: "A declaration of any kind but a claim", because a proof speaks of all of them, and each can have a counterpart in the code.

- What states a claim is a theorem or another declaration whose type is a proposition, and a property, a temporal property, an assumption or a trusted invariant of a Veil model. It is linked to a criterion, if to anything.
- An assumption is a claim too, although nothing proves it: code does not do what it says, but relies on it.
- What 0107, 0109, "Report a term that no criterion refers to", and 0121, "Let code follow the definitions and the types that the propositions of any criterion use", say of the type that is linked to a term holds of its declaration, whatever its kind.
- Whether the kind fits the term is judged in review.

The rules are stated by `TRACE_006`, and described in [docs/formal-base.md](../formal-base.md#links-to-terms).

### Consequences

* Good, because propositions become shorter: `¬ used a n`.
* Good, because a component of the state represents a term without a ghost relation that only gives it another name.
* Bad, because the form of a declaration no longer tells what kind of code corresponds to it, so review has more to ask.
* Bad, because a term can be represented in several ways, such as by a predicate or by the type of what satisfies it, and the spec has to choose.

## Pros and Cons of the Options

### A declaration of any kind but a claim

* Good, because the rule does not depend on what a term names.
* Bad, because Kukw has to tell claims apart, in Lean and in Veil.

### A type only

* Good, because a type says which values are meant, and code often has a type for them.
* Bad, because what happens has no type, and what is said of something gets a roundabout one.

### A type, a predicate or an action, but no component of the state of a Veil model

* Good, because each of them is a declaration of Lean under the name that the spec gives it.
* Bad, because a record of the state, such as a reservation, is what many terms name.

### A declaration of any kind

* Good, because nothing has to be checked.
* Bad, because a term would be represented by a statement about it, which no code corresponds to.
