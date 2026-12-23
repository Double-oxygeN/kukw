---
status: accepted
date: 2026-12-23
---

# Keep the glossary in one module of the requirements

## Context and Problem Statement

0082, "Define the terms that requirements share in a glossary of Lean declarations", declares terms in the formal base.
The library `Requirements` has one module for each requirement area, and these modules do not import each other.
A module that refers to a term imports the module that declares it.
Where are the terms declared?
This was asked in [#99](https://github.com/Double-oxygeN/kukw/issues/99).

## Decision Drivers

* A person reviews the terms in one place.
* Requirements of any area can refer to a term without a cycle of imports.
* The layout of the formal base is the same in every project.

## Considered Options

* One module of its own, `Requirements/Glossary.lean`
* The module of the area that a term is closest to
* Any module of `Requirements`

## Decision Outcome

Chosen option: "One module of its own, `Requirements/Glossary.lean`", because the whole glossary is then read in one place, and the modules of the areas import it while it imports none of them.
The layout is described in [docs/formal-base.md](../formal-base.md#layout).

### Consequences

* Good, because no reference to a term can make a cycle of imports.
* Bad, because the module grows with the terms of every area, and branches that change terms next to each other conflict.
* Bad, because a change to the glossary builds every module that imports it again.
* Bad, because a project cannot name the module of an area `Glossary`.

## Pros and Cons of the Options

### One module of its own, `Requirements/Glossary.lean`

* Good, because it is the same in every project.
* Bad, because a term is apart from the requirements that use it most.

### The module of the area that a term is closest to

* Good, because a term is next to the requirements that it is closest to.
* Bad, because two areas that use terms of each other would import each other, which Lean rejects.
* Bad, because the glossary is spread over the areas.

### Any module of `Requirements`

* Good, because each project arranges its terms as it likes.
* Bad, because nothing says where the glossary is read.
