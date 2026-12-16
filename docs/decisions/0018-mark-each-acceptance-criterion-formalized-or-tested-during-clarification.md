---
status: accepted
date: 2026-12-16
---

# Mark each acceptance criterion formalized or tested during clarification

## Context and Problem Statement

Which criteria of a requirement were formalized, and which were left to tests, used to be decided by whoever wrote the spec; asked why, most of the criteria left to tests turned out to be formalizable.
How is it decided, and checked, that each criterion is covered?

## Decision Drivers

* Whether each criterion is formalized is decided during clarification, where the formal level of the requirement is decided, not while the spec is written.
* Each kind of coverage is checked by machine.

## Considered Options

* Each criterion is marked formalized or tested during clarification, and both marks are checked
* No marks: every criterion that nothing links to is reported
* Marks, all checked with the comments of the tests

## Decision Outcome

Chosen option: "Each criterion is marked formalized or tested during clarification, and both marks are checked", because the decision whether a criterion is formalized is then made, recorded and checked, and a criterion that could be formalized is not left to tests by whoever writes the spec.
The marks are stated by `REQ_003`, the check of criteria marked formalized by `TRACE_003`, and that of criteria marked tested by `TRACE_005`.
The cycle in [docs/vision.md](../vision.md#the-kukw-cycle) states that clarification decides the marks.

### Consequences

* Good, because a criterion marked formalized without a spec, or marked tested without a test, fails a check.
* Good, because the reason why a criterion is only tested is recorded with it.
* Bad, because the decision has to be made for every criterion of a requirement that is formalized.

## Pros and Cons of the Options

### Each criterion is marked formalized or tested during clarification, and both marks are checked

* Good, because the decision is made during clarification.
* Bad, because the requirements carry one more piece of information for each criterion.

### No marks: every criterion that nothing links to is reported

* Good, because the format needs no marks.
* Bad, because a criterion that is to be formalized passes when a test links to it, and the comments of tests have to be read for any report.

### Marks, all checked with the comments of the tests

* Good, because there is one check.
* Bad, because the criteria to be formalized are not checked until the comments of tests are read.
