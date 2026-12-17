---
status: accepted
date: 2026-12-16
---

# Identify a requirement by the prefix of its area and a number

## Context and Problem Statement

A clarified requirement needs a stable ID, by which every artifact links to it.
The ID has to work for every target project, whatever tools it uses.
What is the ID of a requirement made of?

## Decision Drivers

* IDs stay stable and do not depend on GitHub or on any other tool of a particular project.
* The ID shows what the requirement is about.

## Considered Options

* The prefix of a declared area and a number in sequence within the area
* A sequence independent of areas, such as `REQ-0001`
* The number of the Issue that the requirement came from

## Decision Outcome

Chosen option: "The prefix of a declared area and a number in sequence within the area", because it shows the area of a requirement at a glance, and needs no tool of a particular project.
IDs and areas are described in [docs/formal-base.md](../formal-base.md#ids-and-areas); areas and the form of IDs are stated by `REQ_004`, the next ID of an area by `REQ_001`, and withdrawn IDs by `REQ_002`.

### Consequences

* Good, because the area of a requirement is visible wherever it is linked.
* Bad, because changes that add requirements to the same area may take the same number.
* Neutral, because the prefix of an ID stays the same when a requirement turns out to belong to another area: the ID does not change.

## Pros and Cons of the Options

### The prefix of a declared area and a number in sequence within the area

* Good, because the ID shows the area of a requirement at a glance.
* Bad, because each project has to declare its areas.

### A sequence independent of areas, such as `REQ-0001`

* Good, because no areas have to be declared.
* Bad, because the ID says nothing about the requirement.

### The number of the Issue that the requirement came from

* Good, because the ID needs no sequence of its own.
* Bad, because not every target project tracks its requirements as Issues.
