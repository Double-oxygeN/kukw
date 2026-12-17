---
status: proposed
date: 2026-12-17
---

# Let one condition of a criterion have several responses with the same mark

## Context and Problem Statement

Acceptance criteria are written in [EARS](https://alistairmavin.com/ears/), as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
A criterion of a requirement whose decided formal level is "specified" or higher is marked `formalized` or `tested` during clarification, and a claim that is partly formalized and partly tested is split into two criteria; the criteria of other requirements have no mark.
Under one condition, the system often does several things, such as "print an error on standard error and exit with status 1".
In the [trial](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7572824575), allowing one response per criterion turned 21 criteria into 35, and allowing several turned them into 30. No link needed the 5 extra criteria.
Does a criterion have one response, or may it have several?

## Decision Drivers

* A condition is written once.
* A property, a theorem or a test is linked to a criterion that it covers as a whole.

## Considered Options

* Several responses, all with the same mark
* One response

## Decision Outcome

Chosen option: "Several responses, all with the same mark", because the extra criteria of one response each repeat a condition and serve no link, and responses with different marks are still split, so that every link still covers its whole criterion.
A criterion still states one claim: one condition, with its responses of one mark, which each link covers as a whole.
The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a condition is written once for what the system does under it.
* Bad, because a test or a spec linked to a criterion has to cover each of its responses, which review checks.

## Pros and Cons of the Options

### Several responses, all with the same mark

* Good, because the number of criteria stays as it is.
* Bad, because whether a criterion has one response or several is not checked; the slot is text.

### One response

* Good, because each response can be linked on its own.
* Bad, because a condition is repeated in several criteria, which can drift apart.
