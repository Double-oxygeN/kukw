---
status: proposed
date: 2026-12-18
---

# Write out a pattern of EARS as one English sentence

## Context and Problem Statement

`kukw show-requirements` shows the pattern of [EARS](https://alistairmavin.com/ears/) of each acceptance criterion for review, as clarified in [#105](https://github.com/Double-oxygeN/kukw/issues/105).
A criterion gives its slots after fixed keywords, `where`, `while`, `when` or `if`, and `shall`, in the order of EARS; its slots have no system, which is always the system whose requirement it is; and the text of its slots may be in any language.
How is a pattern written out?

## Decision Drivers

* A reviewer reads a criterion as EARS writes it.
* The keywords stand out from the text of the slots, whatever its language.
* The output is the same in every project.

## Considered Options

* One English sentence, with the keywords in upper case and the subject `THE SYSTEM`
* One line for each keyword, followed by the text of its slot, as the `criterion` syntax writes it

## Decision Outcome

Chosen option: "One English sentence, with the keywords in upper case and the subject `THE SYSTEM`", because it is the form of EARS that readers know, and the keywords in upper case stand apart from the slots in any language.
The clauses are separated by commas, and `THEN` follows the clause of `IF`, as in EARS, although the `criterion` syntax has no `then`.
The subject is always `THE SYSTEM`, since a criterion has no slot for the system and a project declares no name for it.
The rules that follow are stated by `VIEW_001`.

### Consequences

* Good, because a criterion reads as one requirement sentence.
* Bad, because a sentence whose slots are in another language than English mixes two languages.
* Bad, because the system is named `THE SYSTEM`, not by its name.

## Pros and Cons of the Options

### One English sentence, with the keywords in upper case and the subject `THE SYSTEM`

* Good, because it is how EARS writes a requirement.
* Bad, because it mixes languages when the slots are not in English.

### One line for each keyword, followed by the text of its slot, as the `criterion` syntax writes it

* Good, because no subject is added, and the languages are kept apart by lines.
* Bad, because a criterion does not read as one sentence.
