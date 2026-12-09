---
status: accepted
date: 2026-12-09
---

# Link specs and tests to named acceptance criteria

## Context and Problem Statement

[Decision 0002](0002-write-requirements-as-lean-declarations.md) gives a requirement a list of acceptance criteria as strings, in a field of their own "so that tests can be matched against the individual criteria", but gives them no reference that a link can name.
[Decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md) links specs, implementation and tests to the ID of a requirement.
[Decision 0005](0005-check-the-axioms-of-proofs-by-the-decided-formal-level.md) links a requirement whose decided formal level is "proved" only to the theorems that prove it.

Taking Kukw's first requirements through the cycle ([#24](https://github.com/Double-oxygeN/kukw/issues/24), [#35](https://github.com/Double-oxygeN/kukw/issues/35)) showed the cost of this.
With Veil, each theorem that `#gen_theorems` adds assumes all properties and invariants of the model, so each requirement to be proved was linked to every one of them, 70 names for each of two requirements, and the theorems of the `doesNotThrow` conditions were left out unnoticed.
These links did not say which acceptance criterion a property formalizes: the mapping existed only as a comment in the spec, which nothing checked, so review of the criteria against the formulas was no more precise than before.
Which criteria were formalized and which were left to tests was decided by the agent while writing the model, not during clarification; asked why, most of them turned out to be formalizable.

How is an acceptance criterion referenced, and is it decided how it is verified? How do specs and tests link to it? How is the proof of a requirement to be proved found, and how is it checked that the criteria are covered?

## Decision Drivers

* Review compares one criterion, stated in one sentence, against the formula or the test that checks it.
* What a machine can decide, such as which theorems prove a property of a Veil model, is not written by hand.
* A link is checked by machine where it can be, and a reference does not silently point to another criterion when the criteria change.
* Whether each criterion is formalized is decided during clarification, where the formal level of the requirement is decided, not while the spec is written.
* The form works the same way for every target project, and the form of trace links changes only once, together with the links from the implementation and the tests to spec declarations ([#38](https://github.com/Double-oxygeN/kukw/issues/38)).

## Considered Options

How a criterion is referenced:

* By a name, as `<ID>.<name>`
* By its position, as `<ID>.<n>`

What `formalizes` and `-- kukw: tests` link to:

* Always to criteria
* To criteria, or to the requirement for its statement

How the proof of a requirement to be proved is found:

* The spec links the properties of a Veil model, and Kukw finds their proof
* The spec lists the theorems by hand, as in decision 0005

How the coverage of the criteria is checked:

* Each criterion is marked formalized or tested during clarification, and both marks are checked
* No marks: every criterion that nothing links to is reported
* Marks, all checked with the comments of the tests

## Decision Outcome

Chosen options: "By a name", "Always to criteria", "The spec links the properties of a Veil model, and Kukw finds their proof", and "Each criterion is marked formalized or tested during clarification, and both marks are checked", because a name stays attached to its criterion, the criteria of a requirement then cover its statement and each link names one claim, the theorems that a machine can find are not listed by hand, and the decision whether a criterion is formalized is made, recorded and checked.

This record decides the form for every target project, Kukw included.

### Criteria

A requirement declares its criteria in an `acceptance` section of the `requirement` command, each with a doc comment that states it, a name, and a mark:

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .proved
  acceptance
    /-- `kukw --version` prints `kukw` followed by the version on standard output. -/
    criterion prints_version tested "the output is at the boundary of the model"
    /-- The version follows Semantic Versioning. -/
    criterion semantic_version formalized
```

* A criterion states one claim, so that it can be linked on its own. A criterion whose claim is partly formalized and partly tested is split.
* Each criterion becomes the declaration `<ID>.<name>`, such as `CORE_001.prints_version`, so that Lean resolves a reference to it. Its name is unique within its requirement.
* During clarification, each criterion of a requirement whose decided formal level is "specified" or higher is marked `formalized`, when a spec formalizes it, or `tested` with the reason why it is not formalized, such as the boundary of the model. The criteria of a requirement whose formal level is "none" are not marked.
* `title`, `formalLevel` and `acceptance` are written in this order.

### Links

* `formalizes` names a criterion, never the requirement alone: `formalizes CORE_001.semantic_version with ...`. The commands reject a criterion that does not exist, a requirement, and a withdrawn requirement.
* Inside a Veil model, `formalizes` links properties of the model. The proof of a property is every verification condition that Veil generates for the model, except the alternatives that it does not prove, such as those in the style of transitions: for the initializer and every action, one for every property and invariant, and one for `doesNotThrow`. Each of them assumes all properties and invariants of the model. `formalizes` records them when it links a property, so it is written after `#gen_spec`, and `#gen_theorems` runs before it, so that the theorems exist.
* A theorem proved by hand is linked with the proposition that it proves, and Lean checks that the type of the theorem is the proposition, unfolding only reducible definitions, such as `>` for `<`: `formalizes CORE_001.semantic_version as ∀ v, isSemVer (render v) with render_isSemVer`. A proposition that holds only once a definition is computed, such as `1 = 1` for a theorem `next [] = 1`, is rejected, so that the proposition says what the theorem says. One link states one proposition with one theorem, which may be declared in an imported module. A theorem is not linked without `as`.
* Other declarations, such as the actions of a Veil model, may be linked to a requirement that is not to be proved, as before.
* Tests link to criteria: `-- kukw: tests CORE_001.prints_version`. A test may link to a criterion marked `formalized` too, when it checks the claim of the spec with representative values. The implementation keeps linking the requirement: `-- kukw: implements CORE_001`.

### Checks

* `kukw check-axioms` checks, for every requirement to be proved that a spec links to, that every linked theorem and every theorem of the proof of every linked property exists and does not depend on `sorryAx`. A link to a property without verification conditions, or to a declaration that is neither a theorem nor a property linked inside its model, fails the check.
* `kukw check-links`, run at the root of a project, reports every criterion marked `formalized` that no `formalizes` links to, among the requirements and specs that the root modules `Requirements` and `Specs` of the formal package import, as they were last built. It exits with status 1 when it reports a criterion.
* Whether every criterion marked `tested` has a test that links to it is checked with the comments of the tests, which `kukw check-links` reads when the check of `kukw:` comments is added ([#29](https://github.com/Double-oxygeN/kukw/issues/29)).

This replaces parts of three decisions, which stay accepted for the rest:

* [Decision 0002](0002-write-requirements-as-lean-declarations.md): the acceptance criteria are named declarations with marks, instead of a list of strings in the field `acceptance`.
* [Decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md): `formalizes` and the comments of tests link to criteria instead of requirements, and model checks and proofs are linked through the properties that formalize criteria.
* [Decision 0005](0005-check-the-axioms-of-proofs-by-the-decided-formal-level.md): a requirement to be proved is linked to the properties of a Veil model, whose proof Kukw finds, and to theorems with their propositions, instead of only to theorems; a link to a property is no longer an error.

### Consequences

* Good, because each link names one criterion, and a link to a theorem states its formula next to it, which is what the theorem states, so review compares one sentence against one formula.
* Good, because the proof of a property of a Veil model is found by Kukw, from what Veil records, so no verification condition is left out, and its links name a few properties instead of every theorem.
* Good, because whether each criterion is formalized is decided during clarification and recorded in the requirement, and a criterion marked `formalized` without a spec fails a check.
* Good, because a reference to a criterion that does not exist fails the build, also after criteria are reordered or removed.
* Bad, because the format of requirements changes, and every requirement with criteria and every link is written again.
* Bad, because criteria get names, which have to be chosen and kept short.
* Bad, because a property of a Veil model is linked only inside its model, after `#gen_theorems`, and a link to it states no proposition, since no theorem says that it holds in every reachable state ([#60](https://github.com/Double-oxygeN/kukw/issues/60)).
* Bad, because the proof of a property depends on how Veil records its verification conditions, which may change with Veil.
* Neutral, because `formalized`, `tested`, `criterion` and `acceptance` are not keywords: they keep being usable as identifiers in files that import `Kukw.Requirement`.

### Confirmation

The tests of Kukw check that the `requirement` command declares criteria with their statements and marks, and rejects duplicate names, names of fields, missing statements, missing marks, empty reasons and marks of a requirement that is not formalized; that `formalizes` links criteria, records the proof of a property of a Veil model without its alternatives, checks the proposition of a theorem, and rejects a requirement, a withdrawn requirement, a theorem without `as`, a theorem that does not prove the proposition and a proposition that holds only once a definition is unfolded, and links a theorem of an imported module; that `kukw check-axioms` reports missing theorems, properties without verification conditions, theorems that depend on `sorryAx` through a trusted SMT solver, and declarations that are not proofs; and that `kukw check-links` reports exactly the criteria marked `formalized` that nothing links to.
Review checks that criteria are split into single claims, and that the reasons of tested criteria hold.

## Pros and Cons of the Options

### By a name, as `<ID>.<name>`

* Good, because inserting, reordering or removing criteria does not make a link point to another criterion.
* Good, because a name tells what the link is about where it is written.
* Bad, because the format of requirements changes, and names have to be chosen.

### By its position, as `<ID>.<n>`

* Good, because the format of requirements does not change.
* Bad, because inserting or reordering criteria makes existing links point to other criteria, and only a position beyond the last criterion is found.

### Always to criteria

* Good, because the criteria then cover the statement of the requirement, and a coverage check over criteria covers the requirement.
* Bad, because what a property formalizes of the statement has to be stated as a criterion.

### To criteria, or to the requirement for its statement

* Good, because existing links stay valid.
* Bad, because links to the whole requirement remain, and say no more than before.

### The spec links the properties of a Veil model, and Kukw finds their proof

* Good, because no theorem is listed by hand, and none is left out.
* Bad, because Kukw depends on what Veil records about the verification conditions of a model, which only code that runs while elaborating can read, so the link is written inside the model.

### The spec lists the theorems by hand, as in decision 0005

* Good, because nothing is guessed and nothing depends on Veil.
* Bad, because a requirement is linked to every theorem of its model, which says nothing about the criteria, and whether the list is complete is checked in review.

### Each criterion is marked formalized or tested during clarification, and both marks are checked

* Good, because the decision is made during clarification, and a criterion that could be formalized is not left to tests by whoever writes the spec.
* Bad, because the check of tested criteria waits for the check of the comments of tests.

### No marks: every criterion that nothing links to is reported

* Good, because the format needs no marks.
* Bad, because a criterion that is to be formalized passes when a test links to it, and the comments of tests have to be read for any report.

### Marks, all checked with the comments of the tests

* Good, because there is one check.
* Bad, because the criteria to be formalized are not checked until the comments of tests are read.

## More Information

[docs/vision.md](../vision.md) is updated in the same pull request: clarification also decides, for each acceptance criterion, whether it is formalized or tested.
How the implementation and the tests name the spec declarations that they follow and check, after a semicolon in the same comment, is decided in [#38](https://github.com/Double-oxygeN/kukw/issues/38), together with this record, so that the form of trace links changes only once.
Whether a link to a property of a Veil model can state its proposition is investigated in [#60](https://github.com/Double-oxygeN/kukw/issues/60).
