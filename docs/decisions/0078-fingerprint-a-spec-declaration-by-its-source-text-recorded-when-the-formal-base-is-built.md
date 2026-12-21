---
status: proposed
date: 2026-12-21
---

# Fingerprint a spec declaration by its source text, recorded when the formal base is built

## Context and Problem Statement

0076, "Judge the artifacts of each criterion together, with a fingerprint of each", keeps a fingerprint of each spec declaration linked to a criterion with `formalizes`.
0064, "Show a formal definition as the spec writes it", has `formalizes` record the text of the claim of a theorem or a property when the formal base is built, and the `kukw` command reads it from the build, without Veil.
The following was found with Lean v4.35.0 and the pinned revision of Veil, on a Veil model whose properties state that ghost flags, which its actions set, are never set:

- Building a module again from the same source gave the same `.olean`, byte for byte, also for a module with a model check.
- A comment added above the model changed the terms of none of its declarations.
- The condition in an action that sets the flag of a linked property, changed by adding `∧ False` so that the property holds vacuously, still passed the model check, and changed the term of the action only: the terms of the linked properties stayed the same. The term of a property refers to the state and the theory of the model, not to its actions.
- Not checked: whether the terms stay the same after an update of Lean or Veil. They are built from constants that Veil generates, such as `State.Label` and `_auto_N`.

This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115).
What does the fingerprint of a spec declaration cover?

## Decision Drivers

* A change to a Veil model that can make a linked property hold vacuously, such as a changed guard, makes the judgment stop counting.
* An update of Lean or Veil does not make every judgment stop counting.
* The fingerprint comes from the build that is read, as the text of 0064 does.
* Code and specs are fingerprinted in the same way, as text.

## Considered Options

* The source text, recorded by `formalizes` when the formal base is built: the whole Veil model for a declaration of a Veil model, and the declaration for any other declaration
* The elaborated terms: every declaration of the Veil model for a declaration of a Veil model, and for any other declaration its type with the definitions of the formal base that it uses
* The elaborated terms of the linked declarations only

## Decision Outcome

Chosen option: "The source text, recorded by `formalizes` when the formal base is built: the whole Veil model for a declaration of a Veil model, and the declaration for any other declaration", because the whole model covers a change to a guard, the text does not change with an update of Lean or Veil, and it is recorded from the build, as 0064 records the text of a claim.

- The rules are stated by the requirement of the command of 0075, "Record the judgment of the artifacts of a criterion with an interactive command", [#117](https://github.com/Double-oxygeN/kukw/issues/117).

### Consequences

* Good, because a change to any action, guard or property of a model makes the judgments of the criteria linked to the model stop counting.
* Good, because an update of Lean or Veil that leaves the source as it is keeps the judgments.
* Bad, because a change to a comment or to the layout of the source makes the judgment stop counting.
* Bad, because a change to the proof of a theorem makes the judgment stop counting, although the questions are about its proposition.
* Bad, because a definition that a theorem uses outside its declaration, such as in another module, is covered by no fingerprint.
* Bad, because a formal base built with an earlier Kukw has to be built again, so that `formalizes` records the text.

## Pros and Cons of the Options

### The source text, recorded by `formalizes` when the formal base is built: the whole Veil model for a declaration of a Veil model, and the declaration for any other declaration

* Good, because it is stable across updates of Lean and Veil, and is read without Veil.
* Bad, because it is sensitive to comments and layout, and does not follow the definitions that a declaration uses.

### The elaborated terms: every declaration of the Veil model for a declaration of a Veil model, and for any other declaration its type with the definitions of the formal base that it uses

* Good, because a comment or a change of layout changes nothing, and a change to a definition in another module is found.
* Bad, because an update of Lean or Veil that changes how a term is built can make every judgment stop counting.
* Bad, because a fingerprint has to be a hash of a canonical form of the terms, such as SHA-256: `Expr.hash` of Lean has no fixed algorithm and only 32 bits.

### The elaborated terms of the linked declarations only

* Good, because it is the smallest fingerprint.
* Bad, because a change to a guard that makes a linked property hold vacuously leaves the fingerprint as it is, as found above.
