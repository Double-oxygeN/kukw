---
status: accepted
date: 2026-12-19
---

# Let one condition of a criterion have several responses with the same verification level

## Context and Problem Statement

Acceptance criteria are written in [EARS](https://alistairmavin.com/ears/), and each criterion has the verification level decided for it during clarification, `untested`, `tested`, `modelChecked` or `proved`, so a claim that is partly proved and partly tested is split into two criteria.
Under one condition, the system often does several things, such as "print an error on standard error and exit with status 1".
One condition was allowed several responses with the same mark, as decided in 0058, "Let one condition of a criterion have several responses with the same mark", which this record supersedes now that the marks are replaced by the verification levels.
In the [trial](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7572824575) of that decision, allowing one response per criterion turned 21 criteria into 35, and allowing several turned them into 30. No link needed the 5 extra criteria.
Does a criterion have one response, or may it have several?

## Decision Drivers

* A condition is written once.
* A property, a theorem or a test is linked to a criterion that it covers as a whole.

## Considered Options

* Several responses, all with the same verification level
* One response

## Decision Outcome

Chosen option: "Several responses, all with the same verification level", because the extra criteria of one response each repeat a condition and serve no link, and responses with different levels are still split, so that every link still covers its whole criterion.
A criterion still states one claim: one condition, with its responses of one level, which each link covers as a whole.
The rule is stated in [docs/formal-base.md](../formal-base.md#acceptance-criteria).

### Consequences

* Good, because a condition is written once for what the system does under it.
* Bad, because a test or a spec linked to a criterion has to cover each of its responses, which review checks.

## Pros and Cons of the Options

### Several responses, all with the same verification level

* Good, because the number of criteria stays as it is.
* Bad, because whether a criterion has one response or several is not checked; the slot is text.

### One response

* Good, because each response can be linked on its own.
* Bad, because a condition is repeated in several criteria, which can drift apart.
