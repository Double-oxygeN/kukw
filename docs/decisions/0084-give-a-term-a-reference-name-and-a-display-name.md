---
status: accepted
date: 2026-12-23
---

# Give a term a reference name and a display name

## Context and Problem Statement

Criteria, specs and the implementation refer to the terms of 0082, "Define the terms that requirements share in a glossary of Lean declarations".
A reference stands inside the sentence of a criterion, which may be written in any language, while a `kukw:` comment and a link of a spec need a name that a machine reads.
A requirement is referenced by an ID with a number, and an acceptance criterion by its name within its requirement.
How is a term referenced, and how is it shown?
This was asked in [#99](https://github.com/Double-oxygeN/kukw/issues/99).

## Decision Drivers

* A criterion that refers to a term reads as a sentence, in the language of the project.
* A reference does not silently point to another term.
* A reader sees which words of a criterion are terms.

## Considered Options

* A reference name, such as `veil_property`, and an optional display name, such as "property of a Veil model"
* A reference name only
* An ID with a number, such as `TERM_001`

## Decision Outcome

Chosen option: "A reference name, such as `veil_property`, and an optional display name, such as "property of a Veil model"", because the reference stays a short name that a machine reads, and what a person reads is a sentence.

- Links and references use the reference name.
- `kukw show-requirements` shows a reference in a criterion as the display name of the term. With colors, a term has a color of its own, so that it is told apart from the other words.
- A term without a display name is shown by its reference name.

The forms are stated by the requirement of [#123](https://github.com/Double-oxygeN/kukw/issues/123).

### Consequences

* Good, because a criterion reads naturally where it is shown, also in a language that is not written in identifiers.
* Good, because the display name can change without changing the references.
* Good, because a reference in the formal base to a term that was renamed or removed fails the build.
* Bad, because the source of a criterion shows the reference name, not what `kukw show-requirements` shows.
* Bad, because without colors a term is not told apart from the words around it.
* Bad, because a display name is put into a sentence as it is, so its inflection, such as a plural, has to fit there.

## Pros and Cons of the Options

### A reference name, such as `veil_property`, and an optional display name, such as "property of a Veil model"

* Good, because each name serves its reader.
* Bad, because a term has two names to keep.

### A reference name only

* Good, because there is one name.
* Bad, because a sentence with identifiers in it is hard to read.

### An ID with a number, such as `TERM_001`

* Good, because the reference stays when the meaning of a name drifts.
* Bad, because the source of a criterion cannot be read without the glossary.
