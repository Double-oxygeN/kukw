---
status: accepted
date: 2026-12-19
---

# Call how strongly a criterion is guaranteed its verification level

## Context and Problem Statement

Each acceptance criterion now has a level, decided during clarification, that states how strongly it is guaranteed: `untested`, `tested`, `modelChecked` or `proved`, as decided in 0066, "Decide the verification level of each acceptance criterion during clarification".
The documents, the requirements, the reports of the commands and the v1.0 goal name this level.
The level of a requirement was called its "formal level", whose values were all about formalization.
What is the level called?

## Decision Drivers

* The name covers every level, also `tested` and `untested`, which formalize nothing.
* The name is not confused with the stage of a requirement, which is tracked separately.

## Considered Options

* "verification level"
* "formal level", as before
* "assurance level"

## Decision Outcome

Chosen option: "verification level", because each level names how a criterion is verified, by tests, by model checking or by proof, or that it is not, and the name says what the commands check.
The term is defined in [docs/vision.md](../vision.md#terminology).

### Consequences

* Good, because `tested` and `untested` are levels of the same kind as `proved`.
* Bad, because the documents, the reports and the Issues that name the formal level are reworded.

## Pros and Cons of the Options

### "verification level"

* Good, because it names what is checked.
* Bad, because "verification" also names model checking and proof alone in some uses, which the levels include but are not limited to.

### "formal level", as before

* Good, because nothing is reworded.
* Bad, because `tested` and `untested` are not formal.

### "assurance level"

* Good, because it names the strength of a guarantee.
* Bad, because it is used for levels of safety standards, which mean something else.
