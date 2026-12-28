---
status: proposed
date: 2026-12-28
---

# Require a definition to follow where a criterion is formalized

## Context and Problem Statement

A proof covers what the specs define.
The specs take some values as given, such as what a declaration is, and they end before a result is written as text.
Code that makes such a value or writes such a result could name a criterion at `proved` like any other code, and nothing told it apart from code that corresponds to a definition: 8 functions of Kukw did.
0104, "Link claims to criteria, types to terms, and code to definitions", has code name the definition that it corresponds to.
What does Kukw do with code that names a formalized criterion and no such definition?
This was asked in [#153](https://github.com/Double-oxygeN/kukw/issues/153).

## Decision Drivers

* Code that no proof covers is not taken for proved.
* Such code is tested, and a missing test is found by a machine.
* The form of the `kukw:` comment stays small.

## Considered Options

* Kukw reports it, and what such code does is stated by a criterion of its own at `tested`
* Kukw does not report it, and a missing `follows` is read as "outside the proof"
* The comment names what the code makes for the specs, with a word of its own

## Decision Outcome

Chosen option: "Kukw reports it, and what such code does is stated by a criterion of its own at `tested`", because the verification level of each criterion then says what is proved and what is tested, and Kukw already asks for a test of a criterion at `tested`.

- Code that names a criterion at `modelChecked` or `proved` names after `follows` a definition that this criterion lets it follow, as decided in 0105, "Let code follow the definitions that the propositions of its criteria use".
- A criterion that no proposition formalizes is reported as such, and not for its code too.
- A definition of the specs that no code follows is not reported, because many only help to state a proposition.
- The text of a spec names the criterion of each value that it takes as given.
- The rules are stated by `TRACE_007`, and described in [docs/trace-links.md](../trace-links.md#code-and-definitions).

### Consequences

* Good, because a criterion at `proved` no longer holds a part that only tests cover without saying so.
* Good, because a reader finds the counterpart of all code whose criterion is formalized.
* Bad, because a requirement has more criteria.
* Bad, because a value that a spec takes as given and that no criterion states is not found by a machine.
* Bad, because a criterion whose propositions use no definition of the specs cannot be implemented without an error, so its spec has to define what it speaks of.

## Pros and Cons of the Options

### Kukw reports it, and what such code does is stated by a criterion of its own at `tested`

* Good, because it needs no new form of a link.
* Bad, because existing criteria have to be split.

### Kukw does not report it, and a missing `follows` is read as "outside the proof"

* Good, because nothing has to be changed.
* Bad, because a forgotten `follows` looks the same, and no test is asked for.

### The comment names what the code makes for the specs, with a word of its own

* Good, because a value that nothing makes could be reported.
* Bad, because a machine cannot tell well which parameters and fields of a spec are such values.
* Bad, because the form of the comment and its proofs change.
