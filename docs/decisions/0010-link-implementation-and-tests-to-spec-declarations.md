---
status: proposed
date: 2026-12-09
---

# Link implementation and tests to the spec declarations they follow and check

## Context and Problem Statement

[Decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md) links the implementation and the tests to requirements with `kukw:` line comments, and specs to requirements with the `formalizes` command.
[Decision 0009](0009-link-specs-and-tests-to-named-acceptance-criteria.md) makes specs and tests link to individual acceptance criteria, while the implementation keeps linking requirements.

The implementation, the tests and the spec are therefore only siblings under a requirement or a criterion.
Nothing says that a function of the implementation follows a function of the spec, or that a test checks the claim of a theorem of the spec with representative values: this is written in plain comments and in the descriptions of pull requests, which nothing reads.
The vision asks for links from requirement to spec, proof, implementation and test ([docs/vision.md](../vision.md)).

How do the implementation and the tests name the spec declarations they relate to, and how are these names checked?
This decides only the links; the implementation is still not proved to match the spec.

## Decision Drivers

* The links of the implementation and the tests keep naming the requirements and the criteria they serve, so that the status of a requirement does not depend on a spec.
* The form of trace links changes only once, together with the references to criteria of decision 0009.
* The form carries over to code in any language that has line comments, as the form of decision 0004 does.
* A name is checked by machine where it can be: the spec declarations are Lean declarations of the formal package, so their names can be resolved in its environment.

## Considered Options

* After a semicolon in the same comment
* A comment of its own for the spec declarations
* Spec declarations instead of requirements

## Decision Outcome

Chosen option: "After a semicolon in the same comment", because the requirement and the spec declarations of one artifact stand together, the links to requirements stay as they are, and one comment is read the same way in every language.

This record decides the form for every target project, Kukw included.

### The form

The implementation names the spec declarations that it follows after `follows`, and a test names the spec declarations whose claims it checks after `checks`, in the same `kukw:` comment, after a semicolon:

```lean
-- kukw: implements CORE_001; follows Version.render
def render (v : Version) : String := ...

-- kukw: tests CORE_001.semantic_version; checks Version.render_isSemVer
#guard ...
```

* A spec declaration is named by its full Lean name in the formal package, written as identifiers separated by dots, such as `Version.render`, or `RingDec.elect` for an action of a Veil model. A name that needs `«»` is not supported.
* Before the semicolon, a comment names at least one requirement, after `implements`, or one criterion, after `tests`, as decided in decisions 0004 and 0009. `follows` and `checks` do not stand alone.
* `follows` stands only after `implements`, and `checks` only after `tests`. Several names are separated by commas, and a comment has at most one semicolon.
* A named declaration only has to exist in the formal package. It does not have to be linked with `formalizes` to one of the requirements or criteria of the same comment, so that the implementation can follow a definition or an action of a model.
* `checks` names only propositions: theorems and properties of a Veil model. A test checks their claim with representative values. Definitions and actions are named from the implementation, with `follows`.
* Only the marker `kukw:` is matched without regard to case, as before. The kinds, `follows` and `checks` are written in lower case.

### Checks

* Kukw reads a `kukw:` comment, without the characters that start the comment in its language, into its kind, its references and its spec declarations, or into an error that says what is wrong with its form.
* The check of `kukw:` comments ([#29](https://github.com/Double-oxygeN/kukw/issues/29)) resolves the names in the environment of the formal package, and checks that what `checks` names is a theorem or a property of a Veil model. Until then, review checks the names.

This replaces a part of decision 0004, which stays accepted for the rest: a `kukw:` comment names spec declarations too, after a semicolon, in addition to the IDs of requirements, and a link records the names of spec declarations in addition to the ID of a requirement or the name of a criterion.

### Consequences

* Good, because it is written where each part of the implementation and each test stands which part of the spec it follows or checks, and the plain comments that named theorems become links that Kukw reads.
* Good, because the links to requirements and criteria stay valid, and a comment without a semicolon keeps its meaning.
* Good, because the spec declarations are Lean names, so the check of `kukw:` comments can resolve them, as Lean resolves the links of specs.
* Bad, because a comment gets longer, and a test that checks several theorems names all of them.
* Bad, because the names are not checked when the code is built, and a renamed spec declaration is found only by the check of `kukw:` comments, or in review until it exists.
* Neutral, because a spec declaration that the implementation follows need not be linked to a criterion, so `follows` says nothing about which criterion the followed part of the spec formalizes.

### Confirmation

The tests of Kukw check that a `kukw:` comment is read into its kind, its references and its spec declarations, with the marker matched without regard to case, and that a comment of a wrong form is rejected with the reason: an unknown kind, no reference, a reference that is not a requirement ID after `implements` or not a criterion after `tests`, `checks` after `implements`, `follows` after `tests`, a missing name and a second semicolon.
Review checks that the implementation and the tests that relate to a spec name its declarations, and, until the check of `kukw:` comments exists, that the names exist in the formal package and that `checks` names theorems or properties of a Veil model.

## Pros and Cons of the Options

### After a semicolon in the same comment

The option described in [Decision Outcome](#decision-outcome).

* Good, because one comment says what an artifact serves and which part of the spec it relates to.
* Good, because the links to requirements stay as they are.
* Bad, because a comment gets longer.

### A comment of its own for the spec declarations

```lean
-- kukw: implements CORE_001
-- kukw: follows Version.render
```

* Good, because each line stays short.
* Bad, because a line of spec declarations can stand without a requirement, or above another artifact than its requirement after the code is moved, and the reader has to pair the lines.

### Spec declarations instead of requirements

```lean
-- kukw: follows Version.render
```

* Good, because the requirement could be found from the links of the spec.
* Bad, because an artifact that follows a declaration that no `formalizes` links would serve no requirement, and an artifact of a requirement without a spec would need another form.
* Bad, because the links of the implementation to requirements, which decision 0004 decided, would change for every project.

## More Information

The form was decided in [#38](https://github.com/Double-oxygeN/kukw/issues/38), together with the references to criteria of decision 0009, so that the form of trace links changes only once.
Reading the comments is the requirement [#49](https://github.com/Double-oxygeN/kukw/issues/49); resolving the names in the formal package is part of the check of `kukw:` comments in [#29](https://github.com/Double-oxygeN/kukw/issues/29).
As decided in decision 0004, the final form of links in code of any target language is decided in [#17](https://github.com/Double-oxygeN/kukw/issues/17), and this record is revisited with it.
