---
status: proposed
date: 2026-12-19
---

# Decide the verification level of each acceptance criterion during clarification

## Context and Problem Statement

A requirement held the formal level decided for it during clarification, "none", "specified", "model-checked" or "proved", and each criterion of a requirement at "specified" or higher was marked `formalized` or `tested` with a reason, as decided in 0018, "Mark each acceptance criterion formalized or tested during clarification", which this record supersedes.
Meanwhile the unit of a guarantee moved to the criteria: links name criteria, never a requirement alone, and responses that are verified differently are split into different criteria.
A level for the whole requirement did not state the strength of its guarantees: a requirement whose criteria were all marked `tested` could be declared "proved", and the checks passed, because nothing was linked to check; a requirement with some of its criteria proved was called "proved"; and the criteria of a requirement at "none" had no mark, so no check reported a criterion that no test named.
This was raised and clarified in [#106](https://github.com/Double-oxygeN/kukw/issues/106).
What does clarification decide about how each criterion is verified, and what does a requirement hold?

## Decision Drivers

* The strength of each guarantee is stated where it is checked, on the criterion.
* A check does not pass because there is nothing to check.
* Every criterion is checked, whatever the requirement that it belongs to.

## Considered Options

* A verification level for each criterion, `untested`, `tested`, `modelChecked` or `proved`, with no reason, and no level for the requirement
* A formal level for the requirement and a mark for each criterion, as before
* A verification level for each criterion, and a level of the requirement derived from them
* A verification level for each criterion, with the reason of a level below `proved`

## Decision Outcome

Chosen option: "A verification level for each criterion, `untested`, `tested`, `modelChecked` or `proved`, with no reason, and no level for the requirement", because each level then states the guarantee of the claim that it belongs to, and each is checked as it requires.
The form is stated by `REQ_006`, and the checks of the levels by `TRACE_002`, `TRACE_003`, `TRACE_005` and `CHECK_001`.
The levels and what each requires are described in [docs/formal-base.md](../formal-base.md#verification-levels), and how far each criterion is taken in [docs/vision.md](../vision.md#formalize-what-matters).

### Consequences

* Good, because a criterion at `proved` that no spec links to, or at `tested` that no test names, fails a check, whatever the other criteria of its requirement are.
* Good, because a requirement is not called "proved" when only some of its criteria are.
* Bad, because every criterion of every requirement gives a level, also of a requirement that is not formalized at all.
* Bad, because why a criterion is only tested is no longer recorded with it; review reads it from the criterion.

## Pros and Cons of the Options

### A verification level for each criterion, `untested`, `tested`, `modelChecked` or `proved`, with no reason, and no level for the requirement

* Good, because the level and the claim are in one place.
* Good, because the form is short: one word after the name of the criterion.
* Bad, because the status of a requirement as a whole has to be read from its criteria.

### A formal level for the requirement and a mark for each criterion, as before

* Good, because it needs no change.
* Bad, because the level of the requirement can claim more than its criteria are verified for, and the checks pass.

### A verification level for each criterion, and a level of the requirement derived from them

* Good, because a requirement can be summarized by one level.
* Bad, because a derived level, such as the weakest of its criteria, hides what is stronger, and a stronger one claims more than holds.

### A verification level for each criterion, with the reason of a level below `proved`

* Good, because the reason why a criterion is not proved is kept.
* Bad, because the reasons repeated each other, such as "the output is at the boundary of the model", and no check reads them.
