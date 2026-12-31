---
status: accepted
date: 2026-12-31
---

# Call a requirement only what is declared as one

## Context and Problem Statement

The word "requirement" was used for what is declared in the formal base, for what is written down before it is clarified, and for what was withdrawn.
Kukw sees only what is declared, and says of the rest nothing that it could check.
The criteria and the documents told these apart with "clarified requirement", "declared requirement" and "withdrawn requirement", but not everywhere.
What is called a requirement?
This was asked in [#160](https://github.com/Double-oxygeN/kukw/issues/160).

## Decision Drivers

* A word has one meaning in the requirements of Kukw and in the rules for target projects.
* What Kukw states of requirements holds of everything that is called one.
* A project can speak of what it has not clarified yet, wherever it keeps it.

## Considered Options

* Only what is declared, and "draft requirement" for what has no ID yet
* Only what is declared, and "draft" for what has no ID yet
* Everything from the first idea on, with an adjective for each state

## Decision Outcome

Chosen option: "Only what is declared, and "draft requirement" for what has no ID yet", because Kukw then says "requirement" without an adjective for all that it sees, and the name of what comes before says what it is to become.

- A draft requirement is outside of what Kukw controls. The project decides where it keeps one and how it tracks it. No term of the glossary and no command of Kukw speaks of it.
- "Draft" stays the first stage toward delivery. The project tracks it. What Kukw sees starts with the declaration.
- That a requirement is clarified is what its declaration says (0005, "Give a requirement its ID when it is clarified"). Kukw cannot check it.
- What is withdrawn is an ID (0123, "Withdraw an ID with a declaration that takes the place of its requirement").

The words are defined in [docs/vision.md](../vision.md#terminology), and where a requirement is declared is described in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because "clarified" and "declared" are no longer needed to say which requirements are meant.
* Good, because the border of what Kukw controls is seen in the words.
* Bad, because a draft requirement is not a requirement, although its name says "requirement".
* Bad, because "requirements" in general, as in "requirements analysis", is wider than this meaning.

## Pros and Cons of the Options

### Only what is declared, and "draft requirement" for what has no ID yet

* Good, because people understand the name without an explanation.
* Bad, because the name has to be read as one word.

### Only what is declared, and "draft" for what has no ID yet

* Good, because the word "requirement" is not in it.
* Bad, because "draft" alone does not say of what, and a spec or a record can be a draft too.

### Everything from the first idea on, with an adjective for each state

* Good, because this is how the word is used in general.
* Bad, because every statement on requirements has to say which ones it means, and the ones that do not are read in different ways.
