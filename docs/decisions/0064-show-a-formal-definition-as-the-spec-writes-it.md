---
status: proposed
date: 2026-12-18
---

# Show a formal definition as the spec writes it

## Context and Problem Statement

`kukw show-requirements` shows, for review, the declarations that formalize each acceptance criterion: the theorems and the properties of Veil models that a spec links to the criterion with `formalizes`, as clarified in [#105](https://github.com/Double-oxygeN/kukw/issues/105).
A reviewer reads what each declaration claims, to compare it with the criterion.
The `kukw` command reads the formal base as it was last built, from the environment of its modules, and does not load Veil.
In what form is the claim of a declaration shown?

## Decision Drivers

* A reviewer reads the claim in the form that the author of the spec wrote and reviewed.
* What is shown is what was built, not a source that may have changed since.
* The `kukw` command does not depend on Veil to read the formal base.

## Considered Options

* The text that the spec writes, recorded by `formalizes` when the formal base is built
* The type of the declaration, pretty-printed by the `kukw` command from the build
* The source text at the position of the declaration, read by the `kukw` command

## Decision Outcome

Chosen option: "The text that the spec writes, recorded by `formalizes` when the formal base is built", because it is the claim as its author wrote it, Lean has checked it against the declaration, and it comes from the build that is read.
For a theorem, the text is the proposition after `as`; for a property of a Veil model linked inside its model, its expression as the model writes it.
Any other declaration is shown without a text.
The rules that follow are stated by `VIEW_001`.

### Consequences

* Good, because a theorem is shown with the proposition that its link states, which Lean checks against its type.
* Good, because the text of a property is read while Veil is loaded, when the spec is built.
* Bad, because a property of a Veil model linked outside its model, and any declaration that is neither a theorem nor a property, is shown without its claim.
* Bad, because a formal base built with an earlier Kukw records no text, and is built again.

## Pros and Cons of the Options

### The text that the spec writes, recorded by `formalizes` when the formal base is built

* Good, because it is what the author wrote, with its notation.
* Good, because it matches the build.
* Bad, because the trace links record more data.

### The type of the declaration, pretty-printed by the `kukw` command from the build

Tried on Kukw's own formal base: without Veil loaded, a property of a Veil model is shown as its parameters of types and instances, such as `{ρ σ area : Type} → [area_dec_eq : DecidableEq area] → …`, and a theorem without its notation, such as `Eq (RequirementIdText.nextNumber List.nil) 1`.

* Good, because it needs no change to the trace links.
* Bad, because a property of a Veil model is not readable.
* Bad, because a theorem is shown without the notation that the spec uses.

### The source text at the position of the declaration, read by the `kukw` command

* Good, because it is what the author wrote.
* Bad, because a property of a Veil model has no position of its own.
* Bad, because the source can differ from the build that is read.
* Bad, because the text of a theorem includes its proof.
