---
status: proposed
date: 2026-12-17
---

# Leave the system out of the slots of a criterion

## Context and Problem Statement

A criterion gives its pattern of [EARS](https://alistairmavin.com/ears/) with fixed keywords and a string for each slot, as decided in [#67](https://github.com/Double-oxygeN/kukw/issues/67).
Every pattern names the system: "the <system> shall <response>".
The requirements of a project are requirements on one system, the project itself.
Where is the system named?

## Decision Drivers

* A criterion is written with as few slots as it needs.
* A criterion reads the same in every project.

## Considered Options

* No slot for the system: the subject is always the system whose requirement it is
* A name of the system, declared once for each project
* A slot for the system in each criterion

## Decision Outcome

Chosen option: "No slot for the system: the subject is always the system whose requirement it is", because every requirement of a project is on the same system, so a slot would repeat it in every criterion, and a name declared once would add a setting that only a rendering uses.
The slot after `shall` holds what the system does.
The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a criterion has one slot fewer.
* Bad, because a criterion cannot name a part of the system as its subject; the part is named in its response instead.

## Pros and Cons of the Options

### No slot for the system: the subject is always the system whose requirement it is

* Good, because nothing is repeated.
* Bad, because a sentence put together from the slots says "the system" rather than its name.

### A name of the system, declared once for each project

* Good, because the system is named in a rendering.
* Bad, because it is one more declaration or setting for each project.

### A slot for the system in each criterion

* Good, because a criterion can name a part of the system as its subject.
* Bad, because the same name is written in every criterion.
