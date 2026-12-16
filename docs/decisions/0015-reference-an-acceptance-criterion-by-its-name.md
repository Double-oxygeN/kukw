---
status: accepted
date: 2026-12-16
---

# Reference an acceptance criterion by its name

## Context and Problem Statement

A requirement has acceptance criteria, each stating one claim, so that a spec or a test can be matched against an individual criterion.
A link to a criterion needs a reference to it.
How is an acceptance criterion referenced?

## Decision Drivers

* A reference does not silently point to another criterion when the criteria change.
* A reference is checked by machine where it can be.
* A reference says what the link is about where it is written.

## Considered Options

* By a name, as `<ID>.<name>`
* By its position, as `<ID>.<n>`

## Decision Outcome

Chosen option: "By a name, as `<ID>.<name>`", because a name stays attached to its criterion when criteria are inserted, reordered or removed, and it tells what the link is about.
The declaration of criteria is stated by `REQ_003`.

### Consequences

* Good, because a reference to a criterion that does not exist fails the build of a spec, also after criteria are reordered or removed.
* Bad, because criteria get names, which have to be chosen and kept short.

## Pros and Cons of the Options

### By a name, as `<ID>.<name>`

* Good, because inserting, reordering or removing criteria does not make a link point to another criterion.
* Good, because a name tells what the link is about where it is written.
* Bad, because names have to be chosen.

### By its position, as `<ID>.<n>`

* Good, because criteria need no names.
* Bad, because inserting or reordering criteria makes existing links point to other criteria, and only a position beyond the last criterion is found.
