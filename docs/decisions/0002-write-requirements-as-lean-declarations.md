---
status: accepted
date: 2026-12-06
---

# Write clarified requirements as Lean declarations

## Context and Problem Statement

Kukw needs a format for clarified requirements ([#10](https://github.com/Double-oxygeN/kukw/issues/10)): with a stable ID, a tracked location, trace links, and the formal level decided during clarification.
[#10](https://github.com/Double-oxygeN/kukw/issues/10) also asks for a reference to the Issue the requirement came from; see "Origin" under [Further choices](#further-choices).

The format is used by every target project, and Kukw is one of them (see [docs/vision.md](../vision.md#terminology)).
Target projects follow different processes.
In the simplest case, an agent asks a developer for their requirements directly, and a requirement is written down only once it is clarified.
Kukw itself keeps requirements that are not clarified yet as GitHub Issues, but this is part of Kukw's own process, not of the format.

This record decides two things that [docs/vision.md](../vision.md) is updated to state (see [More Information](#more-information)):

* A requirement gets its stable ID when it is clarified ([the Kukw cycle](../vision.md#the-kukw-cycle)).
* Clarified requirements and specs are written in Lean 4 and Veil, whatever language the target project is implemented in, so that the relation from requirements to the design is checked by machine, and review is focused on whether a formalized requirement captures the intent and whether the implementation follows the verified model (principle 4).

It also follows principle 5 of the vision: every artifact links back to the requirement it serves.

How is a clarified requirement written, how is it identified, and where does this repository keep it?

## Decision Drivers

* Requirements live where the properties and models that formalize them live, so that the links between them can be checked by machine.
* Kukw, written in Lean, has to read the format.
* IDs stay stable and do not depend on GitHub or on any other tool of a particular project.
* Each piece of information is recorded once, so that copies cannot drift apart.
* A requirement explains itself and stays short. Questions asked during clarification are a means to make it precise, not part of it (principle 6).

## Considered Options

* Lean declarations made with a Kukw command (a Lean DSL)
* Markdown files with TOML front matter
* TOML files

## Decision Outcome

Chosen option: "Lean declarations made with a Kukw command (a Lean DSL)", because it is the only option that puts requirements into the same Lean environment as the properties and models that formalize them, so that the links between them are references to declarations, which the compiler checks.

This record decides the format for every target project, Kukw included, and how this repository uses it.

### The format for every target project

Requirements:

* A requirement is declared with the `requirement` command of the module `Kukw.Requirement`.
  Its doc comment is the statement of the requirement.
  Its fields are a short `title`, the `formalLevel` decided during clarification (`none`, `specified`, `modelChecked` or `proved`), and its `acceptance` criteria, if there are any.
* The statement and the acceptance criteria explain the requirement on their own. What was learned during clarification is written into them, and the clarifying questions are not recorded. A requirement that becomes complex is split into simpler ones.
* The format holds no stage and no version. The status of a requirement is tracked outside it. Changes to a requirement are detected from its content and from the links to it (see below).
* Requirements are declared in Lean modules of the target project, also when the code of the project is written in another language. This record does not fix how these modules are laid out in a project.

IDs:

* A requirement gets its ID when it is clarified, that is, when it is declared.
* The ID is a Lean identifier made of the prefix of an area, an underscore, and a number padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`.
  Each number has only this one form, so that `CORE_001` and `CORE_0001` cannot both be declared.
  It is the name of the declaration, and it is written in the same form everywhere, in Lean and in other languages.
* Numbers are assigned in sequence within an area, starting at `001`.
* Each project declares its own areas with the `requirement_area` command, whose doc comment describes the area.
* The commands reject an ID of another form, an ID whose area is not declared, an ID or an area that is already declared, also in another module, and a requirement without a statement.

Trace links:

* The requirement holds no links to the artifacts that serve it; the artifacts link to it (principle 5).
  Kukw computes the links from a requirement to its artifacts from the links that point to it.
* How the links are written, including how an artifact records which content of the requirement it was checked against, is decided in [#11](https://github.com/Double-oxygeN/kukw/issues/11) for Kukw's own Lean code and in [#17](https://github.com/Double-oxygeN/kukw/issues/17) for any target language.

### How this repository uses the format

The location of Kukw's own requirements, the library `KukwRequirements` named in this record, is replaced by [decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md).

* Each area has one module, `KukwRequirements/<Area>.lean`, that declares the area and all of its requirements.
  The modules belong to the library `KukwRequirements`, separate from the library `Kukw`, and the root module `KukwRequirements.lean` imports every area module.
  The library builds every module in `KukwRequirements/`, also one that the root module does not import yet.
* The areas are independent of the `area:` labels on GitHub.
* The pull request that adds a requirement links the Issue it was clarified from, so the intent behind the requirement can be traced through the pull request, and the Issue can refer to the requirement.
* The status of a requirement is tracked with the labels of its Issue (see [CONTRIBUTING.md](../../CONTRIBUTING.md#moving-information-from-a-to-b)).
* The rest of the directory layout is decided in [#21](https://github.com/Double-oxygeN/kukw/issues/21), consistently with this one.

### Consequences

* Good, because a reference to a requirement from Lean code that imports the requirements, such as properties, models, proofs and tests, is a reference to a declaration, which the compiler checks.
* Good, because the commands check the form, the area and the uniqueness of every ID, and the uniqueness of every area, when the requirements are built, so CI catches mistakes in them.
* Good, because the links to a requirement are recorded only once, at the artifact.
* Good, because Kukw's own requirements and those of other target projects are written and read in the same way.
* Bad, because reading requirements needs Lean, and a target project keeps a Lean package for its requirements, even when its code is in another language and none of its requirements is formalized.
* Bad, because requirements are read as Lean source, not as rendered Markdown.
* Bad, because in this repository, pull requests that add requirements to the same area change the same file and may conflict. Two pull requests that take the same number usually show up as such a conflict.
* Bad, because the library `Kukw` cannot import `KukwRequirements` without passing Kukw's own requirements on to every project that depends on Kukw, where their IDs could also clash with the project's own. Whether and how Kukw's own code links to its requirements is decided in [#11](https://github.com/Double-oxygeN/kukw/issues/11).
* Neutral, because the prefix of an ID stays the same when a requirement turns out to belong to another area: the ID does not change, and in this repository the requirement stays in its module.

### Confirmation

The tests in `KukwTest/Requirement.lean` check the commands, including the rejection of malformed IDs, undeclared areas and duplicate IDs.
CI builds every module of the library `KukwRequirements`, so a requirement that the commands reject fails CI.
Review checks that new requirements follow the rest of this record.

## Pros and Cons of the Options

### Lean declarations made with a Kukw command (a Lean DSL)

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .none
  acceptance := [
    "`kukw --version` prints `kukw` followed by the version on standard output."
  ]
```

* Good, because requirements are in the same Lean environment as the properties and models that formalize them.
* Good, because references from Lean code that imports the requirements are checked by the compiler.
* Good, because the fields are typed, so a misspelled field or formal level is a build error.
* Bad, because long natural-language text has to be written in doc comments and strings.
* Bad, because reading requirements requires Lean and a build of the module.

### Markdown files with TOML front matter

```markdown
+++
id = "CORE-001"
title = "Show the version"
formal-level = "none"
+++

Kukw shall print its version with `kukw --version`.
```

* Good, because GitHub renders the files, and long text reads naturally.
* Good, because Kukw can parse the front matter with `Lake.Toml`, which comes with the Lean toolchain.
* Good, because a target project needs no Lean to write requirements that are not formalized.
* Bad, because requirements stay outside the Lean environment: references to them from properties and models are strings that only Kukw, not the compiler, can check.
* Bad, because the Markdown part has no structure that a machine can check.

### TOML files

* Good, because the whole requirement is structured data that is simple to read by machine.
* Good, because Kukw can parse it with `Lake.Toml`.
* Bad, because long text has to be written in multi-line strings, which is hard to read and review.
* Bad, because requirements stay outside the Lean environment, as with Markdown files.

### Further choices

* **IDs.** A sequence independent of areas (such as `REQ-0001`) and IDs derived from the number of a GitHub Issue were also considered.
  Area prefixes were chosen because they show the area of a requirement at a glance.
  IDs derived from Issue numbers were not chosen, because Issues are part of Kukw's own process, not of every target project.
* **When an ID is assigned.** Assigning it when a requirement is first written down, before clarification, was also considered.
  It was not chosen, because a requirement before clarification is provisional, and in some processes, such as an agent asking a developer directly, it is not written down at all.
* **Form of the ID.** A separate textual form such as `CORE-001`, with a Lean name derived from it, was also considered.
  A single form was chosen, so that no conversion is needed.
* **Origin.** A field that records where a requirement came from, such as the Issue it was clarified from, was also considered.
  It was not chosen, because the vision asks for links from the artifacts to a requirement, not from a requirement to its source, and in some processes, such as an agent asking a developer directly, there is nothing to record.
  In this repository, the pull request that adds a requirement links its Issue instead.
* **Version of a requirement.** A version field written by hand was also considered.
  It was not chosen, because Kukw can tell versions apart from the content of the declaration itself, and tracking changes depends on how the links are written.
* **Clarifications.** Recording the clarifying questions and their answers with the requirement, and keeping a short list of the decisions made during clarification, were also considered.
  Neither was chosen: questions are a means to make a requirement precise, not part of it, and too much recorded information makes implementations worse.
  Instead, the statement explains the requirement on its own, and a complex requirement is split.
* **Acceptance criteria.** Writing them inside the statement was also considered.
  A separate field was chosen, so that tests can be matched against the individual criteria.
* **Source of the area prefixes in this repository.** Taking the prefixes from the `area:` labels on GitHub was also considered.
  Areas declared in the repository were chosen because the labels may be reorganized at any time, while IDs must stay stable.
* **Location in this repository.** One file per requirement, and the directories `requirements/` and `docs/requirements/`, were also considered.
  One module per area was chosen, because the requirements of an area can be read together.
  A separate library was chosen over the library `Kukw`, so that projects that depend on Kukw do not receive Kukw's own requirements, and its name starts with `Kukw`, because Lean module names must be unique across all packages of a build.

## More Information

This record does not cover links between requirements, such as one requirement refining another. They are added to the format when a requirement needs one, in a new decision record.

[docs/vision.md](../vision.md) is updated in the same pull request: it states that a requirement gets its stable ID when it is clarified, why clarified requirements and specs are written in Lean whatever the implementation language is, and that questions and answers are the means to make a requirement precise.
