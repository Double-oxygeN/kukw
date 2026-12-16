---
status: accepted
date: 2026-12-16
---

# Write clarified requirements as Lean declarations

## Context and Problem Statement

Kukw needs a format for the clarified requirements of every target project, Kukw included: with a stable ID, a tracked location, trace links, and the formal level decided during clarification.
Clarified requirements and specs are written in Lean 4 and Veil, whatever language the target project is implemented in, so that the relation from requirements to the design is checked by machine.
In which format is a clarified requirement written?

## Decision Drivers

* Requirements live where the properties and models that formalize them live, so that the links between them can be checked by machine.
* Kukw, written in Lean, has to read the format.
* Each piece of information is recorded once, so that copies cannot drift apart.

## Considered Options

* Lean declarations made with a Kukw command (a Lean DSL)
* Markdown files with TOML front matter
* TOML files

## Decision Outcome

Chosen option: "Lean declarations made with a Kukw command (a Lean DSL)", because it is the only option that puts requirements into the same Lean environment as the properties and models that formalize them, so that the links between them are references to declarations, which the compiler checks.
The form of the declarations is described in [docs/formal-base.md](../formal-base.md#requirements), and their acceptance criteria are stated by `REQ_003`.

### Consequences

* Good, because a reference to a requirement from a spec is a reference to a declaration, which the compiler checks.
* Good, because the commands check the form of every requirement when the requirements are built, so CI catches mistakes in them.
* Good, because Kukw's own requirements and those of other target projects are written and read in the same way.
* Bad, because reading requirements needs Lean, and a target project keeps a Lean package for its requirements, even when its code is in another language and none of its requirements is formalized.
* Bad, because requirements are read as Lean source, not as rendered Markdown.

## Pros and Cons of the Options

### Lean declarations made with a Kukw command (a Lean DSL)

* Good, because requirements are in the same Lean environment as the properties and models that formalize them.
* Good, because the fields are typed, so a misspelled field or formal level is a build error.
* Bad, because long natural-language text has to be written in doc comments and strings.
* Bad, because reading requirements requires Lean and a build of the module.

### Markdown files with TOML front matter

* Good, because the files are rendered, and long text reads naturally.
* Good, because a target project needs no Lean to write requirements that are not formalized.
* Bad, because requirements stay outside the Lean environment: references to them from properties and models are strings that only Kukw, not the compiler, can check.
* Bad, because the Markdown part has no structure that a machine can check.

### TOML files

* Good, because the whole requirement is structured data that is simple to read by machine.
* Bad, because long text has to be written in multi-line strings, which is hard to read and review.
* Bad, because requirements stay outside the Lean environment, as with Markdown files.
