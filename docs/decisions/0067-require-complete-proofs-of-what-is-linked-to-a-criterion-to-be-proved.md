---
status: accepted
date: 2026-12-19
---

# Require complete proofs of what is linked to a criterion to be proved

## Context and Problem Statement

`kukw check-axioms` required complete proofs of a requirement whose decided formal level was "proved", as decided in 0020, "Require complete proofs of a requirement whose decided formal level is "proved"", which this record supersedes.
A requirement no longer has a level: each acceptance criterion has the verification level decided for it during clarification.
A spec can be merged before its proofs are complete, and a project may contain `sorry`s on purpose meanwhile, while Lean can tell which axioms a declaration depends on.
Which proofs must not depend on `sorryAx`?

## Decision Drivers

* A check of Kukw works the same way for every target project: it assumes nothing that not every project has, such as an issue tracker.
* The check fails when a criterion that is to be proved has no complete proof, so that it does not pass because there is nothing to check.
* A spec can be merged before its proofs are complete, unless a criterion that it formalizes is to be proved.

## Considered Options

* The proofs of what is linked to a criterion whose decided verification level is `proved`
* The proofs of every criterion of a requirement whose criteria are all at `proved`
* The proofs of what is linked to a criterion whose status says that it reached `proved`
* None; the declarations that depend on `sorryAx` are only listed

## Decision Outcome

Chosen option: "The proofs of what is linked to a criterion whose decided verification level is `proved`", because the level is in the formal base, next to the claim that is proved, so the check needs nothing outside it.
A declaration linked to two criteria at different levels is checked as the level of each link requires.
The check is stated by `TRACE_002` and `CHECK_001`.

### Consequences

* Good, because the check works the same way in every project.
* Good, because a criterion at `proved` is checked also when the other criteria of its requirement are not proved.
* Bad, because the proofs of a criterion to be proved are complete when its spec links them, and cannot be merged in parts.

## Pros and Cons of the Options

### The proofs of what is linked to a criterion whose decided verification level is `proved`

* Good, because the level is in the formal base, and the check needs no access to where the status is kept.
* Bad, because proofs of a criterion to be proved are merged complete.

### The proofs of every criterion of a requirement whose criteria are all at `proved`

* Good, because a requirement that is proved as a whole is checked as a whole.
* Bad, because a criterion at `proved` of a requirement with a tested criterion is not checked.

### The proofs of what is linked to a criterion whose status says that it reached `proved`

* Good, because a spec with an incomplete proof can be merged, as long as the status does not claim `proved`.
* Bad, because the check depends on how a project keeps its status, and needs a mapping from criteria to where their status is.

### None; the declarations that depend on `sorryAx` are only listed

* Good, because it never blocks a merge.
* Bad, because it leaves the level `proved` to review, which is what the check is for.
