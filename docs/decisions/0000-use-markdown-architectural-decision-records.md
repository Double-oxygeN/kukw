---
status: accepted
date: 2026-12-16
---

# Use Markdown Architectural Decision Records

## Context and Problem Statement

Kukw is a framework for requirements-driven development, and it is developed with its own approach.
The reasons behind decisions about architecture, formats and tools must stay available to future contributors, both humans and AI agents.
In which format are these decisions recorded?

## Decision Drivers

* Decisions are versioned together with the code and reviewed in pull requests.
* Humans and AI agents can read and write the records without special tools.
* The format is structured enough that Kukw could read it later.

## Considered Options

* MADR 4.0
* Free-form decision records in Issues
* A single design document

## Decision Outcome

Chosen option: "MADR 4.0", because it is plain Markdown stored in the repository, its structure is well defined, and it has a template that agents can follow.

### Consequences

* Good, because agents and new contributors find the rationale for existing decisions in one place.
* Good, because the fixed structure makes it possible for Kukw to read decisions in the future.
* Bad, because writing a record takes more effort than leaving a comment in an Issue.

## Pros and Cons of the Options

### MADR 4.0

[MADR](https://adr.github.io/madr/) (Markdown Architectural Decision Records), version 4.0.

* Good, because it is plain Markdown and versioned with the code.
* Good, because it records the considered options and the reasons for the choice.
* Neutral, because optional sections let a record be short when the decision is small.

### Free-form decision records in Issues

* Good, because no extra file is needed.
* Bad, because decisions are lost among other discussion and are not versioned with the code.

### A single design document

* Good, because everything is in one place.
* Bad, because it is hard to see when and why each decision was made, and which decisions replaced others.

## More Information

How the records are written and kept is decided in [decision 0001](0001-keep-each-decision-record-to-one-current-choice.md), and stated in [CONTRIBUTING.md](../../CONTRIBUTING.md#decisions).
Migrating these records into Kukw's own format, once Kukw can track decisions itself, is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit).
