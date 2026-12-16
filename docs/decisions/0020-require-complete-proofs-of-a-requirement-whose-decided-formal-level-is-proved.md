---
status: accepted
date: 2026-12-16
---

# Require complete proofs of a requirement whose decided formal level is "proved"

## Context and Problem Statement

A requirement reaches the formal level "proved" only with proofs that are complete without any axiom other than Lean's standard ones.
A check that reads the source text cannot confirm this: a `sorry` or an axiom that a tactic or a command adds does not appear in the text.
Lean can tell which axioms a declaration depends on, but a project may also contain `sorry`s on purpose, while its proofs are not complete yet.
The requirement holds the formal level decided during clarification, while the level it has reached is part of its status, which is kept outside it, such as in an issue tracker.
Which requirements must have proofs that do not depend on `sorryAx`?

## Decision Drivers

* A check of Kukw works the same way for every target project: it assumes nothing that not every project has, such as an issue tracker.
* The check fails when a requirement that is to be proved has no complete proof, so that it does not pass because there is nothing to check.
* A spec can be merged before its proofs are complete, unless the requirement it formalizes is to be proved.

## Considered Options

* Those whose decided formal level is `proved`
* Those whose status says they reached "proved"
* None; the declarations that depend on `sorryAx` are only listed

## Decision Outcome

Chosen option: "Those whose decided formal level is `proved`", because the decided formal level is in the formal base, so the check needs nothing outside it.
The check is stated by `CHECK_001` and `TRACE_002`.

### Consequences

* Good, because the check works the same way in every project.
* Bad, because the proofs of a requirement to be proved are complete when its spec links them, and cannot be merged in parts.

## Pros and Cons of the Options

### Those whose decided formal level is `proved`

* Good, because the formal level is in the formal base, and the check needs no access to where the status is kept.
* Bad, because proofs of a requirement to be proved are merged complete.

### Those whose status says they reached "proved"

* Good, because a spec with an incomplete proof can be merged, as long as the status does not claim "proved".
* Bad, because the check depends on how a project keeps its status, and needs a mapping from requirements to where their status is.

### None; the declarations that depend on `sorryAx` are only listed

* Good, because it never blocks a merge.
* Bad, because it leaves the formal level "proved" to review, which is what the check is for.
