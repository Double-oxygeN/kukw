---
status: accepted
date: 2026-12-27
---

# Check that the propositions of a criterion use the types of its terms

## Context and Problem Statement

0099, "Represent a term by one type in all specs", and 0100, "Require a type for each term that a formalized criterion refers to", give each term of a formalized criterion one type.
0100 left to review whether the propositions of the criterion use this type.
In the specs that were looked at, 50 of 85 pairs of a criterion and a term had no proposition that uses the type in any way: the propositions were written with what the type is defined with, or left the term out.
Who finds that a proposition does not speak of a term of its criterion, and for which terms?
This was asked in [#151](https://github.com/Double-oxygeN/kukw/issues/151).

## Decision Drivers

* A term that is left out of a claim is found.
* What "in use" means is not worked out again for each proposition by comparing it with the definition of the type.
* The rule holds for every criterion in the same way.

## Considered Options

* Kukw checks every term that the criterion refers to
* Kukw checks the terms of the response only
* Kukw checks every term, except those with a mark that gives a reason
* Review

## Decision Outcome

Chosen option: "Kukw checks every term that the criterion refers to", because a condition is as much a part of a criterion as its response, and an omission that review has to find comes back.

- One proposition of a criterion has to use the type of a term, not each of them, because some state only a part of the criterion.
- There is no exception. A condition that cannot enter a proposition is worded without the term.
- A term without a type and a criterion without a proposition are reported on their own, and not again here.

The rules are stated by `TRACE_007` and `VIEW_001`, and described in [docs/formal-base.md](../formal-base.md#use-of-types).

### Consequences

* Good, because every term of a formalized criterion is seen in one of its propositions.
* Good, because a wrong or a too narrow type is noticed when a proposition has to use it.
* Bad, because the propositions become longer, mostly by their conditions.
* Bad, because a criterion may have to be worded in another way although its meaning does not change.
* Bad, because a type can be named without saying anything of it. Review finds that.

## Pros and Cons of the Options

### Kukw checks every term that the criterion refers to

* Good, because it follows from what is recorded already.
* Bad, because conditions such as "is run at the root of a project" have to be formalized as far as they speak of terms.

### Kukw checks the terms of the response only

* Good, because fewer propositions change: 22 criteria instead of 36, in the specs that were looked at.
* Bad, because 39 of the 85 pairs are not checked, also where the condition is what the criterion is about, such as "if an ID is declared that is in use".

### Kukw checks every term, except those with a mark that gives a reason

* Good, because a term that a spec leaves at its boundary is said to be there.
* Bad, because the syntax grows, and review has to judge each mark.

### Review

* Good, because nothing has to be built.
* Bad, because the relation is not looked at again when a criterion or a type changes.
