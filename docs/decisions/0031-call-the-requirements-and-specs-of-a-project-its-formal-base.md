---
status: accepted
date: 2026-12-16
---

# Call the requirements and specs of a project its formal base

## Context and Problem Statement

The requirements and specs of a target project live together in a Lean package of their own.
"Spec" means only the formal specifications, such as a Veil model and its properties ([terminology](../vision.md#terminology)), so it cannot name the requirements and the specs together, and "formal package" names how they are built, not what they are.
The requirements, the messages of Kukw and the documents need one term for the requirements and specs of a project.
What are they called?

## Decision Drivers

* The term says what the requirements and specs are to the people who write them, also in a project that is not written in Lean.
* The term reads well in the acceptance criteria and the messages of Kukw.

## Considered Options

* "Formal base"
* "Formal package"
* "Formal directory"
* "Formal sources"
* "Formal model"

## Decision Outcome

Chosen option: "Formal base", because it names the requirements and specs of a project together as one body, like a code base, and reads well in the criteria and the messages, such as "the formal base is not built".
The term is defined in the [terminology](../vision.md#terminology).

### Consequences

* Good, because the term names what the requirements and specs are, not how they are built, and "spec" keeps its narrow meaning.
* Neutral, because it is a new term, which the terminology defines.

## Pros and Cons of the Options

### "Formal base"

* Good, because it names the requirements and the specs together, as one body that a project builds up.
* Good, because it reads well where it is built or read.

### "Formal package"

* Good, because it was the term in use.
* Bad, because it names how the requirements and specs are built, a Lake package, which is hard to read for a project that is not written in Lean.

### "Formal directory"

* Good, because it matches the default directory `formal/`.
* Bad, because it names a place, so sentences about the content read badly, such as "the formal directory is not built".

### "Formal sources"

* Good, because it says that the requirements and specs are sources that are built.
* Bad, because it is plural, and it suggests source files rather than one body.

### "Formal model"

* Bad, because it is easily confused with a Veil model, which is one spec.
