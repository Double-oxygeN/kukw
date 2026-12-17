---
status: proposed
date: 2026-12-17
---

# State only behavior that a user observes in acceptance criteria

## Context and Problem Statement

Acceptance criteria are written in [EARS](https://alistairmavin.com/ears/), as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
Some criteria do not describe what the system does, so they fit no pattern:

* A form of data, such as "an ID is the prefix of an area, an underscore and a number padded with zeros to three digits".
* A syntax that a user writes.
* A term that other criteria use, such as "an ID is used when it is declared or withdrawn".

The [trial](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7572824575) forced such criteria into a pattern, such as "the system shall pad the number with zeros", and they read worse.
The [draft](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7573818455) made them a second kind of criterion, definitions.
How are such criteria written?

## Decision Drivers

* A requirement states what a user of the system observes, not how the system works inside.
* A form that a user writes or reads is stated precisely. Otherwise, a criterion that refers to it, such as "shows an ID in the form", holds for any form.
* Specs and tests link to criteria only, and a check of coverage over the criteria covers the requirement.
* There is one kind of criterion, with one rule for its marks.

## Considered Options

* Only behavior: a form as what the system accepts, and terms written out
* Definitions as a second kind of criterion, marked like the others
* Definitions as a second kind of criterion, without marks
* Definitions outside the criteria, in the statement or a document

## Decision Outcome

Chosen option: "Only behavior: a form as what the system accepts, and terms written out", because it keeps the internals of the system out of its requirements and keeps one kind of criterion.
A form stated as what the system accepts is still a pattern of EARS, and it is still precise.

* A form that a user writes or reads is stated as a pair of criteria in one requirement:
  * a Ubiquitous criterion that the system accepts the form, such as "The system shall accept as the ID of a requirement the prefix of a declared area, an underscore and …";
  * an Unwanted criterion that anything else is an error.
* Other criteria refer to the form through that behavior, such as "an ID that the system accepts as the ID of a requirement of the area".
* A term is written out in each criterion that uses it. Whether requirements share a glossary of terms is decided in [#99](https://github.com/Double-oxygeN/kukw/issues/99).
* How the system reads or writes a form inside, such as the function that parses an ID, is not stated in a requirement. Specs may define it, and the theorems about it are linked to the criteria of the form.

The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because every criterion is a pattern of EARS, marked and linked like the others, and the check of coverage covers forms as well.
* Good, because a requirement does not change when only the inside of the system changes.
* Bad, because a term that several criteria use is repeated in each of them.
* Bad, because a form takes two criteria, one that accepts it and one that rejects the rest.

## Pros and Cons of the Options

### Only behavior: a form as what the system accepts, and terms written out

* Good, because the clauses that the trial had to force read naturally when they say what the system accepts or shows, rather than what it does inside.
* Bad, because terms are repeated.

### Definitions as a second kind of criterion, marked like the others

* Good, because a form or a term is stated once, and specs link to it.
* Bad, because criteria have two kinds, and a term, which is formalized by no theorem of its own, has no fitting mark.
* Bad, because a definition invites stating how the system works inside.

### Definitions as a second kind of criterion, without marks

* Good, because only claims are marked.
* Bad, because nothing checks a definition, and a test that a form is accepted has no criterion to link to.

### Definitions outside the criteria, in the statement or a document

* Good, because every criterion is in a pattern.
* Bad, because specs and tests cannot link to the statement or to a document, and a document is not checked.
