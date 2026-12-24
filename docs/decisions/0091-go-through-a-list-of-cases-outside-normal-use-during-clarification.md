---
status: accepted
date: 2026-12-24
---

# Go through a list of cases outside normal use during clarification

## Context and Problem Statement

The checks of Kukw follow the acceptance criteria, so they do not find behavior that no criterion states.
Of the first 8 bugs reported for Kukw, 6 were about such behavior: [#44](https://github.com/Double-oxygeN/kukw/issues/44), [#45](https://github.com/Double-oxygeN/kukw/issues/45), [#69](https://github.com/Double-oxygeN/kukw/issues/69), [#70](https://github.com/Double-oxygeN/kukw/issues/70), [#76](https://github.com/Double-oxygeN/kukw/issues/76) and [#81](https://github.com/Double-oxygeN/kukw/issues/81).
Most of them were about error messages, or about a project that is not set up, and they were found by using Kukw, mostly in validation.
How does clarification find the cases outside the normal use of a feature?
This was asked in [#122](https://github.com/Double-oxygeN/kukw/issues/122).

## Decision Drivers

* A case that no criterion states is found before the spec and the implementation, when a change costs least.
* Every target project can use it, whatever its system is.
* A requirement stays short: not every case needs a criterion.

## Considered Options

* A list of kinds of cases, which clarification goes through
* A rule that every requirement has a criterion for unwanted behavior
* No list: whoever clarifies the requirement thinks of the cases

## Decision Outcome

Chosen option: "A list of kinds of cases, which clarification goes through", because the bugs fall into a few kinds that come back in every feature, and a list asks about them without demanding a criterion for each.
The list and the outcomes of a case are in [docs/clarification.md](../clarification.md#cases-outside-normal-use); what only concerns commands is a part of its own.

### Consequences

* Good, because each case is decided, instead of being left to the implementation.
* Good, because agents and people ask the same questions.
* Bad, because clarification takes longer.
* Neutral, because the list is natural-language text: Kukw does not check that it was used.

## Pros and Cons of the Options

### A list of kinds of cases, which clarification goes through

* Good, because it names the kinds of cases that were missed before, and grows with what is learned.
* Bad, because a kind that is not in the list can still be missed.

### A rule that every requirement has a criterion for unwanted behavior

* Good, because a machine could check it.
* Bad, because one such criterion says nothing about the other cases, and a requirement without unwanted behavior would need one for form's sake.

### No list: whoever clarifies the requirement thinks of the cases

* Good, because nothing is written or maintained.
* Bad, because this is how the cases of the 6 bugs were missed.
