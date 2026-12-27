---
status: accepted
date: 2026-12-27
---

# Require an implementation and a reference for every term

## Context and Problem Statement

0093, "Link claims to criteria and definitions to terms, never to a requirement alone", has the implementation name the terms that it treats, and has Kukw report each spec definition linked to a term that no implementation follows.
It leaves two cases open: a term that no implementation is linked to, and a term that no criterion refers to.
A link to a term shows how the system treats what the term names, such as the type that represents it, and not that the code can decide what the term applies to.
In the requirements, specs and implementation that were looked at, a criterion referred to each of the 10 terms, and some code treated each of them, also the 4 that no spec had a declaration for.
Does Kukw report such terms?
This was asked in [#127](https://github.com/Double-oxygeN/kukw/issues/127).

## Decision Drivers

* The requirements and the implementation do not drift apart without being seen.
* A vague term is found while it can still be made precise.
* What no longer serves a requirement does not stay in the glossary.
* The same rule holds for criteria and terms where nothing speaks against it.

## Considered Options

* Both are errors, without an exception
* Only a term that no criterion refers to is an error
* Neither is reported

## Decision Outcome

Chosen option: "Both are errors, without an exception", because a term that nothing in the code treats can be where the requirements and the implementation start to drift apart.

- A term such as "customer" is no exception. When nothing can be linked to it, this is an occasion to observe what it consists of and how it is used in practice.
- Several pieces of code linked to one term are not an error. They are a sign to consider whether they should share code.
- With the declarations of the specs that 0093 has the implementation follow, every term is now linked to code, as every criterion is.

The rules are stated by `TRACE_007`, and what a link to a term shows is described in [docs/formal-base.md](../formal-base.md#links-to-terms).

### Consequences

* Good, because a term that only code treats is found from the glossary, and code that treats it without a link is looked for.
* Good, because a term that is left over when a requirement is withdrawn is found.
* Bad, because a term cannot be declared before a criterion refers to it, or merged before its implementation.
* Bad, because someone may add a link that says nothing only to pass the check. Whether a link is adequate is judged in review.
* Bad, because a treatment inside a function, without a declaration of its own, is not found by a machine.

## Pros and Cons of the Options

### Both are errors, without an exception

* Good, because the rule is the same as for criteria, and needs no way to mark an exception.
* Bad, because a word that only gives the criteria their wording needs code to be linked to, or stays out of the glossary.

### Only a term that no criterion refers to is an error

* Good, because words of the world outside the system can be terms without a link.
* Bad, because a missing link of a term that only code treats is not found.

### Neither is reported

* Good, because terms can be collected before the criteria that use them.
* Bad, because the glossary and the code drift apart without being seen.
