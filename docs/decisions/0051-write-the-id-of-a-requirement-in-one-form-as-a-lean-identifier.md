---
status: accepted
date: 2026-12-16
---

# Write the ID of a requirement in one form, as a Lean identifier

## Context and Problem Statement

The ID of a requirement is the name of its Lean declaration, and it is also written in the code and the documents of a project, in any language.
In which form is the ID of a requirement written?

## Decision Drivers

* The ID is written in one form everywhere, so that it can be searched for and needs no conversion.
* Lean rejects an ID that is declared twice.

## Considered Options

* One form, which is the Lean identifier, such as `CORE_001`
* A separate textual form, such as `CORE-001`, with a Lean name derived from it

## Decision Outcome

Chosen option: "One form, which is the Lean identifier, such as `CORE_001`", because no conversion is then needed, and the ID is searched for in one form everywhere.
The form of the ID is described in [docs/formal-base.md](../formal-base.md#ids-and-areas) and stated by `REQ_004`.

### Consequences

* Good, because the ID is the name of the declaration, so Lean rejects an ID that is declared twice.
* Bad, because an ID is written with an underscore, also where a dash would be usual.

## Pros and Cons of the Options

### One form, which is the Lean identifier, such as `CORE_001`

* Good, because no conversion is needed between Lean and other languages, and a search finds every use.
* Bad, because the ID is limited to the characters of a Lean identifier.

### A separate textual form, such as `CORE-001`, with a Lean name derived from it

* Good, because the textual form can use characters that Lean identifiers do not allow.
* Bad, because every tool has to convert between the two forms, and a search for one form misses the other.
