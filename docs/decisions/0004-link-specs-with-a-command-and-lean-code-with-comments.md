---
status: proposed
date: 2026-12-08
---

# Link specs with a checked command and Lean code with comments

## Context and Problem Statement

Every artifact links back to the requirement it serves (principle 5 of [the vision](../vision.md)).
[Decision 0002](0002-write-requirements-as-lean-declarations.md) writes clarified requirements as Lean declarations, whose names are their IDs, and lets the artifacts link to a requirement instead of the requirement listing its artifacts.
[Decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md) keeps requirements and specs in a formal package: specs import the requirements, while the implementation and the tests of a project do not depend on the formal package.

A spec is a Veil model with its properties, model checks and proofs in one `veil module … end` block.
Veil declares each property and each action as a Lean declaration named after the model, such as `RingDec.single_leader`, as soon as it is written, but its syntax gives properties no place for a doc comment or an attribute.
Lean commands other than Veil's, including commands that a library defines, can be written inside the block.
Model checks and proofs are commands that cover the properties of the whole model, not declarations of their own.

How do specs, and the implementation and the tests written in Lean, link to the requirements they serve?
This is the first draft for code written in Lean.
The form for code in any target language is decided in [#17](https://github.com/Double-oxygeN/kukw/issues/17), together with the adapter interface.

## Decision Drivers

* A link is checked by machine where it can be. Lean can check the links of specs, because they import the requirements; it cannot check the links of the implementation and the tests, which do not.
* The form used in implementation and tests carries over to code in other languages, so that Kukw can read links the same way in every project.
* A link is written next to the artifact it belongs to, so that it moves with the artifact when the artifact is renamed or moved.
* Kukw can read the links later, to report the status of requirements and to find the artifacts of a requirement.

## Considered Options

* A command in specs, comments in implementation and tests
* Comments everywhere
* A command in specs, attributes in implementation and tests
* A mapping file

## Decision Outcome

Chosen option: "A command in specs, comments in implementation and tests", because it lets Lean check every link that can be checked when it is built, and it gives the implementation and the tests a form that does not depend on Lean.

### Links from specs

A spec links the declarations that formalize a requirement to it with the `formalizes` command of the module `Kukw.TraceLink`:

```lean
safety [single_leader] leader N ∧ leader M → N = M
formalizes CORE_001 with single_leader
```

* The command names one requirement and one or more declarations, such as the properties or the actions of a Veil model, or a theorem proved by hand.
  It is written after the declarations it names, inside or after the `veil module … end` block.
* Lean resolves the requirement and the declarations when the spec is built, and the command fails if the requirement is not declared with `requirement` or a declaration does not exist.
* The command records each link in the Lean environment, so that Kukw can read the links of all specs of a project.
* Model checks and proofs are linked through the declarations they check: a model check or a proof of a model serves the requirements that the properties of the model formalize.

### Links from implementation and tests written in Lean

The implementation and the tests link to a requirement with a comment on a comment-only line directly above the declaration or command they link, above its doc comment if it has one:

```lean
-- kukw: implements CORE_001
/-- Entry point of the `kukw` command. -/
public def main (args : List String) : IO UInt32 := do
```

```lean
-- kukw: tests CORE_001, CORE_002
#guard ...
```

* The comment is the marker `kukw:`, the kind of the link, and one or more requirement IDs separated by commas.
  The marker is matched without regard to case, so `kukw:`, `Kukw:` and `KUKW:` are the same marker.
  The kind is `implements` for the implementation and `tests` for the tests.
* Several such lines may stand above the same declaration or command.
* The IDs are written in the same form as in the requirements, so that they can be searched for in the text.

### Consequences

* Good, because a link from a spec to a requirement or a declaration that does not exist fails the build, so CI catches it.
* Good, because the links of specs go to properties and actions, so it is visible which part of a model formalizes which requirement.
* Good, because the comment form needs nothing from Kukw and can be written in any language that has line comments.
* Good, because every link is written next to its artifact.
* Bad, because the links of implementation and tests are not checked when they are built. A wrong ID is found only by review or by a check that reads the source text, which is planned in [#29](https://github.com/Double-oxygeN/kukw/issues/29).
* Bad, because the two forms differ, so Kukw reads links from the Lean environment for specs and from the source text for code.
* Bad, because the command name `formalizes` becomes a keyword in every file that imports `Kukw.TraceLink`, and cannot be used as an identifier there.
* Neutral, because each link to a test names one declaration or command, so a test module with many checks of the same requirement repeats the comment.

### Confirmation

The tests of Kukw check that `formalizes` records its links with the full names of the declarations, inside a Veil model and for a requirement declared in an imported module, and that it rejects a requirement or a declaration that does not exist.
Review checks that specs, implementation and tests link to the requirements they serve as described above.

## Pros and Cons of the Options

### A command in specs, comments in implementation and tests

The option described in [Decision Outcome](#decision-outcome).

* Good, because Lean checks the links of specs.
* Good, because the form of the links of code carries over to other languages.
* Bad, because there are two forms.

### Comments everywhere

```lean
-- kukw: specifies CORE_001
safety [single_leader] leader N ∧ leader M → N = M
```

* Good, because there is one form for every artifact.
* Bad, because Lean does not check the links of specs, although it could.

### A command in specs, attributes in implementation and tests

```lean
@[implements CORE_001]
public def main (args : List String) : IO UInt32 := do
```

* Good, because Kukw reads the links of Lean code from the Lean environment, as it does for specs.
* Bad, because the implementation and the tests cannot import the requirements, so the attribute stores the ID as a name that Lean does not check either.
* Bad, because tests written as commands, such as `#guard`, take no attributes.
* Bad, because the form exists only in Lean, and code in other languages needs another one.

### A mapping file

```toml
[CORE_001]
implementation = ["Main.lean:main"]
tests = ["KukwTest/Version.lean"]
```

* Good, because the code is not changed.
* Bad, because the file and the code drift apart when code is renamed or moved.
* Bad, because the link is not visible where the artifact is read or changed.

### Further choices

* **Kinds of links from specs.** Separate commands for properties, model checks and proofs were also considered.
  One command was chosen, because model checks and proofs are commands that cover the properties of the whole model, not declarations of their own, so they are linked through the properties they check.
* **The comment in code.** A tag in the doc comment, such as `@implements CORE_001`, was also considered.
  A line comment of its own was chosen, because tests written as commands have no doc comment, and because it follows the form of the `TODO(#123)` comments that track a `sorry`.

## More Information

A link records only the ID of the requirement.
How an artifact records which content of the requirement it was checked against, so that Kukw can tell which artifacts are stale when a requirement changes ([decision 0002](0002-write-requirements-as-lean-declarations.md)), is decided together with the final form of links in [#17](https://github.com/Double-oxygeN/kukw/issues/17).
This record is revisited when #17 is decided.
