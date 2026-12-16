---
status: accepted
date: 2026-12-16
---

# Give a requirement its ID when it is clarified

## Context and Problem Statement

Target projects follow different processes.
In the simplest case, an agent asks a developer for their requirements directly, and a requirement is written down only once it is clarified.
When does a requirement get its ID?

## Decision Drivers

* The ID is stable: it is never changed or reused.
* The rule works for every target project, also one where a requirement is not written down before it is clarified.

## Considered Options

* When it is clarified, that is, when it is declared
* When it is first written down, before clarification

## Decision Outcome

Chosen option: "When it is clarified, that is, when it is declared", because a requirement before clarification is provisional, and in some processes it is not written down at all.
The cycle in [docs/vision.md](../vision.md#the-kukw-cycle) states this.

### Consequences

* Good, because an ID is given only to a requirement that is precise enough to be linked.
* Bad, because a requirement before clarification has no ID, and is referred to by whatever the project uses to track it, such as an Issue.

## Pros and Cons of the Options

### When it is clarified, that is, when it is declared

* Good, because the ID is the name of the declaration from the start.
* Bad, because an unclarified requirement needs another reference.

### When it is first written down, before clarification

* Good, because a requirement has one reference from the start.
* Bad, because IDs would be used up by requirements that are dropped during clarification, and a process without written drafts would have nothing to number.
