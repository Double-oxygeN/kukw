---
status: accepted
date: 2026-12-19
---

# Report a link that the level of its criterion does not allow with kukw check-links

## Context and Problem Statement

The verification level of an acceptance criterion limits what a spec may link to it: to a criterion at `modelChecked`, only declarations of Veil models linked inside their models, and to one at `proved`, only theorems and properties of Veil models linked inside their models.
`formalizes` resolves a link when the formal base is built, `kukw check-links` reports the criteria that miss a link, and `kukw check-axioms` checks the proofs, and also reported a link of a requirement to be proved that is not a proof.
This was clarified in [#106](https://github.com/Double-oxygeN/kukw/issues/106).
Which command reports a link that the level of its criterion does not allow?

## Decision Drivers

* `formalizes` accepts a link independently of the levels, so that what it accepts does not change with a level.
* The links that a criterion misses and the links that it must not have are reported together.
* `kukw check-axioms` checks the proofs themselves.

## Considered Options

* `kukw check-links`, for every level
* `formalizes`, as an error when the formal base is built
* `kukw check-axioms` for `proved`, as before, and `kukw check-links` for `modelChecked`

## Decision Outcome

Chosen option: "`kukw check-links`, for every level", because it already reports what each level requires of the links, so one command checks the links of a criterion against its level.
`kukw check-axioms` keeps the checks of the proofs: a missing theorem of a proof, a property without verification conditions, and `sorryAx`.
The rules are stated by `TRACE_003` and `TRACE_002`.

### Consequences

* Good, because the links of every criterion are checked against its level in one place.
* Good, because a spec builds while its links are being fixed, and the report names every wrong link at once.
* Bad, because a wrong link is found only when `kukw check-links` runs, not when the spec is built.

## Pros and Cons of the Options

### `kukw check-links`, for every level

* Good, because the check needs only what `formalizes` records.
* Bad, because the check runs after the build.

### `formalizes`, as an error when the formal base is built

* Good, because a wrong link fails the build at once, at its place in the source.
* Bad, because a link that is accepted depends on the level of its criterion, and changing a level breaks the build of the specs.

### `kukw check-axioms` for `proved`, as before, and `kukw check-links` for `modelChecked`

* Good, because `kukw check-axioms` does not change for `proved`.
* Bad, because the links are checked by two commands, depending on the level.
