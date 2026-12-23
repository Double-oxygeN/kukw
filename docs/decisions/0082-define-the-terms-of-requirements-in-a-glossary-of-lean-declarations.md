---
status: accepted
date: 2026-12-23
---

# Define the terms of requirements in a glossary of Lean declarations

## Context and Problem Statement

The criteria of requirements use terms, such as "an ID that is declared or withdrawn" or "a property of a Veil model".
0057, "State only behavior that a user observes in acceptance criteria", had each criterion write such a term out, and left open whether requirements share a glossary ([#99](https://github.com/Double-oxygeN/kukw/issues/99)).
Written out, a term that several requirements use is spread over them, and nothing connects a term, also one that a single requirement uses, to the definitions of the specs and to the code that carry its meaning.
The following was found by reading requirements, specs and an implementation that use the same terms without a glossary:

- The same set was worded in some criteria with an element that others left out, while one function of the implementation gave it to all of them.
- The same words stood for a type in each of several specs, and for two functions of the implementation that decided a border case differently.
- A relation of a spec had the name of a term, but agreed with what the criteria said only under an assumption of the spec.

Each was found only by comparing all the places by hand.
How is a term defined?

## Decision Drivers

* What is spread over several requirements is one thing, defined and reviewed in one place.
* The correspondence between a term, the definitions of the model and the implementation is explicit, so that a person can review whether the model is carried over into the implementation correctly.
* Only a person can judge whether the correspondence is right. A mechanism makes the judgment local and shows what is missing.
* A reference to a term that does not exist is found by a machine.

## Considered Options

* A glossary of Lean declarations in the formal base, to which criteria refer
* An acceptance criterion that defines the term, to which other criteria refer
* A glossary in a document that nothing checks
* No glossary: a term is written out in each criterion that uses it

## Decision Outcome

Chosen option: "A glossary of Lean declarations in the formal base, to which criteria refer", because it gives a term one place to be reviewed, and a declaration of its own kind lets Kukw require the correspondence of exactly the definitions that carry a term.

- A term does not have to be used by several requirements. A term that a single requirement uses is defined in the glossary too, so that the specs and the implementation can link to it.
- How a definition is worded is decided in 0088, "Word the definition of a term as what a user observes".
- A criterion refers to a term in the text of its slots, and Lean resolves the reference when the formal base is built.
- How a reference is written and shown is decided in 0084, "Give a term a reference name and a display name".
- What 0057 said about the content of criteria, that they do not state how the system works inside and that a form is stated by what the system accepts and rejects, is guidance for writing requirements, not a choice. It is kept as such in [docs/formal-base.md](../formal-base.md#acceptance-criteria). A requirement that states a form stays a requirement.

The behavior of Kukw is stated by the requirement of [#123](https://github.com/Double-oxygeN/kukw/issues/123), and the form of the glossary is described in [docs/formal-base.md](../formal-base.md#glossary).
This record supersedes 0057.

### Consequences

* Good, because a term is reviewed once, next to everything that carries its meaning.
* Good, because a misspelled or removed term fails the build.
* Bad, because a requirement is no longer read from its own text alone: a reader who does not know a term looks it up in the glossary.
* Bad, because a term that a criterion writes in plain words, without a reference, is not found.
* Bad, because the text of a slot gets a syntax for references, and a text that already uses its characters has to be changed.

## Pros and Cons of the Options

### A glossary of Lean declarations in the formal base, to which criteria refer

* Good, because terms are declared before the criteria that use them, so Lean resolves the references. In a trial, a reference in the string of a slot was resolved, also in a Japanese sentence, and a misspelled one was an error.
* Good, because a noun, such as "formal base", is defined as naturally as a condition.
* Bad, because Kukw needs a new declaration, and links to it.

### An acceptance criterion that defines the term, to which other criteria refer

* Good, because its verification level and its links exist already.
* Bad, because a definition has to be worded as behavior, "treat as … a …".
* Bad, because a definition is not told apart from other criteria, so a check that the implementation follows the definitions of a term would have to cover every definition of the specs, helpers included.
* Bad, because criteria refer to each other in both directions, so Lean cannot resolve every reference when the criterion is declared.

### A glossary in a document that nothing checks

* Good, because it needs nothing from Kukw.
* Bad, because neither a wrong reference nor a missing correspondence is found.

### No glossary: a term is written out in each criterion that uses it

* Good, because every criterion is read on its own.
* Bad, because the wordings drift apart, as found above, and a review of the term has to find every place that uses it.
