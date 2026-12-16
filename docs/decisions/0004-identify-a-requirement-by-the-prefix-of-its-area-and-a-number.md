---
status: accepted
date: 2026-12-16
---

# Identify a requirement by the prefix of its area and a number

## Context and Problem Statement

A clarified requirement needs a stable ID, by which every artifact links to it.
The ID has to work for every target project, whatever tools it uses, and is written in Lean, where it names the declaration of the requirement, and in the code of the project.
What is the ID of a requirement?

## Decision Drivers

* IDs stay stable and do not depend on GitHub or on any other tool of a particular project.
* The ID is written in one form everywhere, so that it can be searched for and needs no conversion.
* The ID shows what the requirement is about.

## Considered Options

* The prefix of a declared area, an underscore and a number in sequence within the area, as one Lean identifier
* A sequence independent of areas, such as `REQ-0001`
* The number of the Issue that the requirement came from
* A separate textual form, such as `CORE-001`, with a Lean name derived from it

## Decision Outcome

Chosen option: "The prefix of a declared area, an underscore and a number in sequence within the area, as one Lean identifier", because it shows the area of a requirement at a glance, needs no tool of a particular project, and is written in the same form in Lean and in every other language.
The form of the ID and the declaration of areas are described in [docs/formal-base.md](../formal-base.md#ids-and-areas); the next ID of an area is stated by `REQ_001`, and IDs that are withdrawn by `REQ_002`.

### Consequences

* Good, because the area of a requirement is visible wherever it is linked.
* Good, because the ID is the name of the declaration, so Lean rejects an ID that is declared twice.
* Bad, because changes that add requirements to the same area may take the same number; they usually show up as a conflict in the module of the area.
* Neutral, because the prefix of an ID stays the same when a requirement turns out to belong to another area: the ID does not change.

## Pros and Cons of the Options

### The prefix of a declared area, an underscore and a number in sequence within the area, as one Lean identifier

* Good, because the ID tells the area of the requirement.
* Good, because no conversion is needed between Lean and other languages.
* Bad, because each project has to declare its areas.

### A sequence independent of areas, such as `REQ-0001`

* Good, because no areas have to be declared.
* Bad, because the ID says nothing about the requirement.

### The number of the Issue that the requirement came from

* Good, because the ID needs no sequence of its own.
* Bad, because not every target project tracks its requirements as Issues.

### A separate textual form, such as `CORE-001`, with a Lean name derived from it

* Good, because the textual form can use characters that Lean identifiers do not allow.
* Bad, because every tool has to convert between the two forms, and a search for one form misses the other.
