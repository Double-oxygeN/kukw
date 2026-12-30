---
status: accepted
date: 2026-12-30
---

# Show the words of the propositions, and report none of them

## Context and Problem Statement

That every word of a proposition is a term, and that code follows it, is the ideal, and cannot be reached at once.
Until then, a proof may speak of something that no requirement explains, or that nothing in the code corresponds to, and nobody sees it.
What does Kukw say of a word that represents no term, or that no code follows?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A reader of a criterion sees how far its proof is connected to the requirements and to the code.
* Work goes on while words are not terms yet.
* What fails a check is wrong, and not only unfinished.

## Considered Options

* `kukw show-requirements` shows each word with its term and its code, and nothing is reported
* `kukw check-links` reports each word without a term or without code as an error
* `kukw check-links` prints how many words have a term, and how many have code

## Decision Outcome

Chosen option: "`kukw show-requirements` shows each word with its term and its code, and nothing is reported", because a word without them can be right: many declarations only help to state a proposition.

- A word without a term or without code is shown as such. It does not count as a missing link.
- The numbers can be added when they are missed. They do not keep a comment from being removed, which the diff of a pull request shows better.

The rules are stated by `VIEW_001`, and described in [docs/formal-base.md](../formal-base.md#words).

### Consequences

* Good, because review sees which words to ask about.
* Bad, because a comment that is removed from code whose declaration represents no term is reported only when nothing else shows that a criterion is implemented.

## Pros and Cons of the Options

### `kukw show-requirements` shows each word with its term and its code, and nothing is reported

* Good, because the words stand next to the propositions that write them.
* Bad, because nothing asks for progress.

### `kukw check-links` reports each word without a term or without code as an error

* Good, because the ideal is enforced.
* Bad, because terms and links would be made only to satisfy the check. In the specs that were looked at, 128 of 147 words represent no term, and 33 have no code.

### `kukw check-links` prints how many words have a term, and how many have code

* Good, because progress is seen in one line.
* Bad, because a number does not say which word to look at.
