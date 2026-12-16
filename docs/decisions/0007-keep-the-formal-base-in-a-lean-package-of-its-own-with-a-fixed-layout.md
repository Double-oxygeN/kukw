---
status: accepted
date: 2026-12-16
---

# Keep the formal base in a Lean package of its own with a fixed layout

## Context and Problem Statement

Clarified requirements and specs are written in Lean in every target project, also when the code of the project is written in another language.
A project that is not written in Lean has no Lean package for its implementation, so its requirements and specs need a Lean package of their own.
Kukw is developed with Kukw, so its layout is the layout of any target project.
Where do the requirements, specs, model checks and proofs of a target project live, and how are they laid out?

## Decision Drivers

* Kukw is laid out like any other target project, so that developing Kukw exercises what other projects do.
* The layout works for a project in any language, and can be added to an existing project (principles [3](../vision.md#3-adoptable-by-existing-projects) and [4](../vision.md#4-language-agnostic-targets) of the vision).
* Kukw can find the requirements and specs of a project without knowing how that project is organized.
* The implementation does not depend on the requirements and specs, and projects that depend on a project do not receive them.

## Considered Options

* A Lean package of its own, with a fixed layout inside
* Libraries in the Lean package of the project, such as `<Project>Requirements` and `<Project>Specs`
* Any location and layout, declared in a configuration file

## Decision Outcome

Chosen option: "A Lean package of its own, with a fixed layout inside", because it is the only option that gives every project, Kukw included, the same layout, whatever language the project is written in, and it lets Lake, not review, keep the implementation independent of the requirements and specs.
The layout, its libraries and their imports are described in [docs/formal-base.md](../formal-base.md); the directory of the package can be set, as `PROJ_001` states, and the layout inside it stays fixed.

### Consequences

* Good, because Kukw and every other target project have the same layout, and Kukw finds the requirements and specs of a project by fixed names.
* Good, because Lake keeps the implementation independent of the requirements and specs: the package of the implementation does not require the formal base.
* Good, because every spec, model check and proof is built with the package, so CI checks them on every change.
* Bad, because a project written in Lean has two Lake packages, and its code cannot import its requirements, so it links to them with trace links, as the code of any other project does.
* Bad, because the build takes longer with every spec, since model checks and proofs run on every build of a changed spec module.
* Neutral, because the fixed module names `Requirements` and `Specs` must be unique among the packages of a build.

## Pros and Cons of the Options

### A Lean package of its own, with a fixed layout inside

* Good, because it is the same for a project in any language, Kukw included.
* Good, because Lake enforces that the implementation does not depend on the requirements and specs.
* Bad, because a project written in Lean has two Lake packages.

### Libraries in the Lean package of the project, such as `<Project>Requirements` and `<Project>Specs`

* Good, because a project written in Lean has one Lake package.
* Bad, because a project in another language needs a package of its own anyway, so projects written in Lean would be laid out differently from the others.
* Bad, because nothing but review keeps the implementation from importing the requirements and specs, and the names of the libraries differ between projects.

### Any location and layout, declared in a configuration file

* Good, because an existing project can keep requirements and specs wherever it likes.
* Bad, because there is no common layout for tools, documents and agents to rely on, and Kukw has to read the layout from the configuration before it can find anything.
