---
status: accepted
date: 2026-12-17
---

# Let the slots of a criterion be written in any language

## Context and Problem Statement

A criterion gives its pattern of [EARS](https://alistairmavin.com/ears/) with fixed keywords and a string for each slot, as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
A target project may write its requirements in a language other than English.
In which language are criteria written?

## Decision Drivers

* Every target project can write its requirements in its own language.
* The pattern of a criterion is checked the same way in every language.

## Considered Options

* Fixed keywords, and the slots in any language
* English only

## Decision Outcome

Chosen option: "Fixed keywords, and the slots in any language", because the keywords are syntax, which carries the pattern, so the check of the pattern does not depend on the text of the slots.
The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a project writes its requirements in its own language.
* Bad, because the keywords are English in a criterion whose slots are in another language.

## Pros and Cons of the Options

### Fixed keywords, and the slots in any language

* Good, because the pattern is checked by the syntax alone.
* Bad, because a criterion mixes two languages where the keywords are.

### English only

* Good, because a criterion reads as one English sentence.
* Bad, because a project that writes its requirements in another language cannot use Kukw.
