---
status: accepted
date: 2026-12-29
---

# Check that the propositions of a criterion use the declarations of its terms

## Context and Problem Statement

0113, "Represent a term by one declaration in all specs", and 0116, "Require a declaration for each term that a formalized criterion refers to", give each term of a formalized criterion one declaration, which is no longer always a type.
0101, "Check that the propositions of a criterion use the types of its terms", had Kukw check that a proposition uses it, because 50 of 85 pairs of a criterion and a term had no such proposition before.
Who finds that a proposition does not speak of a term of its criterion, and for which terms?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A term that is left out of a claim is found.
* What a term means is not worked out again for each proposition by comparing it with the declaration.
* The rule holds for every criterion and for every kind of declaration in the same way.

## Considered Options

* Kukw checks every term that the criterion refers to
* Kukw checks the terms of the response only
* Kukw checks every term, except those with a mark that gives a reason
* Review

## Decision Outcome

Chosen option: "Kukw checks every term that the criterion refers to", because a condition is as much a part of a criterion as its response, and an omission that review has to find comes back.

- One proposition of a criterion has to use the declaration of a term, not each of them, because some state only a part of the criterion.
- There is no exception. A condition that cannot enter a proposition is worded without the term.
- A term without a declaration and a criterion without a proposition are reported on their own, and not again here.
- The report says that the criterion may speak of another concept, because the easy ways out, to name the declaration somewhere or to drop the reference, would hide it.

The rules are stated by `TRACE_007` and `VIEW_001`, and described in [docs/formal-base.md](../formal-base.md#use-of-declarations).
This record supersedes 0101.

### Consequences

* Good, because every term of a formalized criterion is seen in one of its propositions.
* Good, because a wrong or a too narrow declaration is noticed when a proposition has to use it.
* Bad, because the propositions become longer, mostly by their conditions.
* Bad, because a criterion may have to be worded in another way although its meaning does not change.
* Bad, because a declaration can be named without saying anything of it. Review finds that.

## Pros and Cons of the Options

### Kukw checks every term that the criterion refers to

* Good, because it follows from what is recorded already.
* Bad, because conditions such as "is run at the root of a project" have to be formalized as far as they speak of terms.

### Kukw checks the terms of the response only

* Good, because fewer propositions change: 22 criteria instead of 36, in the specs that 0101 looked at.
* Bad, because 39 of the 85 pairs are not checked, also where the condition is what the criterion is about, such as "if an ID is declared that is in use".

### Kukw checks every term, except those with a mark that gives a reason

* Good, because a term that a spec leaves at its boundary is said to be there.
* Bad, because the syntax grows, and review has to judge each mark.

### Review

* Good, because nothing has to be built.
* Bad, because the relation is not looked at again when a criterion or a declaration changes.
