---
status: accepted
date: 2026-12-17
---

# Keep the doc comment of a criterion beside its slots

## Context and Problem Statement

A criterion gives its pattern of [EARS](https://alistairmavin.com/ears/) with fixed keywords and a string for each slot, as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
Today the doc comment of a criterion states it, and is required.
The slots of the pattern can be in any language, while the keywords are fixed.
Does a criterion keep its doc comment beside its slots?

## Decision Drivers

* A criterion can be read as a sentence in the language of the project.
* What a criterion says is written once, so that two texts do not drift apart.

## Considered Options

* The doc comment stays, required, as the readable statement of the criterion
* No doc comment; the statement is put together from the slots

## Decision Outcome

Chosen option: "The doc comment stays, required, as the readable statement of the criterion", because a sentence put together from fixed keywords and slots in another language does not read naturally, and the doc comment lets a criterion be read as written by the project.
The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a criterion reads naturally in any language.
* Bad, because the doc comment and the slots can drift apart, and only review checks that they agree.

## Pros and Cons of the Options

### The doc comment stays, required, as the readable statement of the criterion

* Good, because the hover and the outputs of the `kukw` command can show the sentence as written.
* Bad, because a criterion holds its content twice.

### No doc comment; the statement is put together from the slots

* Good, because the content is written once.
* Bad, because the sentence mixes the fixed keywords with the language of the slots, and its word order follows the keywords.
