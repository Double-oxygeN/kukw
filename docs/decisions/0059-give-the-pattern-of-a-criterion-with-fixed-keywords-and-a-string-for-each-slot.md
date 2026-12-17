---
status: accepted
date: 2026-12-17
---

# Give the pattern of a criterion with fixed keywords and a string for each slot

## Context and Problem Statement

Acceptance criteria are written in [EARS](https://alistairmavin.com/ears/), as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
A criterion is declared with the `criterion` syntax of the `requirement` command, with a name, a doc comment that states it and, when the decided formal level of its requirement is "specified" or higher, a mark.
A pattern has slots, such as the trigger after "When" and the response after "shall".
How does a criterion give its pattern in Lean, so that the pattern can be checked?

## Decision Drivers

* A missing slot, or a combination of slots that is not a pattern, is rejected when the requirements are built.
* The check does not depend on the language of the text.
* The slots can be read by the `kukw` command and by agents.

## Considered Options

* Fixed keywords in the `criterion` syntax, with a string for each slot
* A tag that names the pattern, with the text in the doc comment
* The doc comment, parsed for the words of the patterns

## Decision Outcome

Chosen option: "Fixed keywords in the `criterion` syntax, with a string for each slot", because Lean then rejects a missing slot or a wrong combination in any language, and the slots are recorded apart.
The concrete syntax is to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because the pattern of every criterion is checked when the requirements are built.
* Good, because each slot can be read apart, such as the condition that a reviewer looks for in a property.
* Bad, because a criterion is longer to write than a doc comment alone.

## Pros and Cons of the Options

### Fixed keywords in the `criterion` syntax, with a string for each slot

* Good, because the shape is checked by the parser, whatever the language of the slots.
* Bad, because the keywords have to fit the syntax of Lean, where some of them, such as `if` and `where`, are taken.

### A tag that names the pattern, with the text in the doc comment

* Good, because it is short.
* Bad, because nothing checks that the text has the slots that the tag names.

### The doc comment, parsed for the words of the patterns

* Good, because the syntax does not change.
* Bad, because the parsing depends on the language of the text, and on its wording.
