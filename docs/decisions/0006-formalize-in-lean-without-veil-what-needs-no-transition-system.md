---
status: accepted
date: 2026-12-09
---

# Formalize in Lean without Veil what needs no transition system

## Context and Problem Statement

[Decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md) describes a spec as a Veil model of a part of a system, together with the properties that formalize its requirements, and keeps one Veil model in each module of the library `Specs`.
Veil specifies and verifies transition systems: a state that actions change.
Some requirements, or parts of them, are about something that is not a transition system, such as a function on data or the text of a format ([#13](https://github.com/Double-oxygeN/kukw/issues/13)).

For example, a requirement may say how a number is written: padded with zeros to three digits, and `1000` after `999`.
A Veil model can treat numbers only as an abstract sort, so this can be stated in a Veil model only through an abstraction, or it is left to tests.
In Lean, it is a function on natural numbers and strings, and its properties are theorems that can be proved directly.

How is a requirement formalized when what it is about is not a transition system?

## Decision Drivers

* A requirement is formalized as directly as possible, so that review can compare the statement with the formal text without an abstraction in between.
* What can be proved is proved, not left to tests.
* Specs are linked and checked the same way, whatever they are written in ([decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md), [decision 0005](0005-check-the-axioms-of-proofs-by-the-decided-formal-level.md)).

## Considered Options

* Lean definitions and theorems, without Veil
* A Veil model in every case
* Tests only

## Decision Outcome

Chosen option: "Lean definitions and theorems, without Veil", because what can be proved without Veil is proved most directly in Lean, and modeling it in Veil is a detour.

* A spec is a Veil model or Lean definitions with theorems about them, whichever states the requirement more directly.
  Veil is used for transition systems, and where model checking is wanted.
  Other parts, such as functions on data and formats, are Lean definitions, and their properties are theorems proved by hand.
* A module of `Specs` holds either one Veil model, as decision 0003 describes, or the Lean definitions of one part of the system and the theorems about them.
  It is named after what it models, as decision 0003 requires.
  A module without a Veil model does not need to import Veil.
* A requirement may be formalized by a Veil model and Lean definitions together, such as a Veil model with an abstract order of numbers and Lean definitions of the numbers themselves.
* Lean definitions and theorems are linked with `formalizes` like any other declaration, and the rules of decision 0005 apply to them: a requirement to be proved is linked only to theorems, and none of them depends on `sorryAx`.
* A Lean spec has no model check. A requirement formalized only in Lean, without a Veil model, is decided as "specified" or "proved".

Decision 0003 stays accepted. This record widens what it describes as a spec and as a module of `Specs`; the rest of decision 0003 is unchanged.

### Consequences

* Good, because properties of data and formats are proved about the definitions themselves, without an abstraction that review has to bridge.
* Good, because fewer criteria are left to tests only because Veil cannot state them.
* Bad, because a Lean spec gets no counterexample from model checking: a wrong statement shows only as a proof that fails, or through concrete examples proved by evaluation.
* Bad, because the proofs of a Lean spec are written by hand, without help from an SMT solver.

### Confirmation

Review checks that a module of `Specs` holds one Veil model or the Lean definitions of one part of the system, and that what a Lean spec states could not be stated more directly in Veil, or the other way round.
`kukw check-axioms` checks the theorems linked to a requirement to be proved, whichever kind of spec they belong to.

## Pros and Cons of the Options

### Lean definitions and theorems, without Veil

* Good, because a function is stated and proved as itself.
* Good, because the module builds without Veil's model checker and SMT solver.
* Bad, because there is no model checker to find counterexamples.

### A Veil model in every case

* Good, because every spec has the same form.
* Bad, because data has to be abstracted into sorts and relations, and the property that is proved is about the abstraction, not about the data.

### Tests only

* Good, because nothing has to be formalized.
* Bad, because what could be proved is only sampled, and the formal level decided for the requirement does not cover it.
