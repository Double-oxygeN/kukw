---
status: accepted
date: 2026-12-08
---

# Check the axioms of proofs by the decided formal level

## Context and Problem Statement

A requirement reaches the formal level "proved" only with proofs that are complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`), as decided in [decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md).
A check that reads the source text cannot confirm this: a `sorry` or an axiom that a tactic or a command adds does not appear in the text.
For example, Veil's `#check_invariants` closes the goals it trusts to the SMT solver with a `sorry`, and `native_decide` adds an axiom that the compiler is trusted.
Lean can tell which axioms a declaration depends on, but a project may also contain `sorry`s on purpose, while its proofs are not complete yet.

Which declarations must not depend on `sorryAx`, where does the check find out, and how is it run?

The status of a requirement, including the formal level it has reached, is not part of the requirement ([decision 0002](0002-write-requirements-as-lean-declarations.md)), and is kept outside the requirement files, such as in an issue tracker.
The requirement holds the formal level decided during clarification (`formalLevel`).
Specs link the properties and the actions of a Veil model to the requirements they formalize, and theorems proved by hand, with `formalizes` ([decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md)).
Veil adds the proofs of the verification conditions of a model to the environment as theorems only with `#gen_theorems`, such as `M.act_p` for an action `act` and a property `p` of a model `M`.
It also adds many other theorems to the namespace of the model, such as equation lemmas, whether or not the properties are proved.

## Decision Drivers

* A check of Kukw works the same way for every target project, Kukw included: it assumes nothing that not every project has, such as an issue tracker or an implementation in Lean.
* The check fails when a requirement that is to be proved has no complete proof, not only when a proof contains a `sorry`, so that it does not pass because there is nothing to check.
* A spec can be merged before its proofs are complete, unless the requirement it formalizes is to be proved.
* The check is cheap enough to run on every pull request.

## Considered Options

Which requirements must have proofs without `sorryAx`:

* Those with the decided formal level "proved" (`formalLevel := .proved`)
* Those whose status says they reached "proved", which is kept outside the repository
* None; the declarations that depend on `sorryAx` are only listed

What counts as the proof of a linked declaration that is not a theorem:

* The theorems of the model it belongs to
* The theorems whose names contain its name, such as `M.act_p` for `M.p`
* The linked declaration only

How the check is run:

* A subcommand of the `kukw` command
* A Lean command, written in a module that imports the modules to check

## Decision Outcome

Chosen options: "Those with the decided formal level 'proved'", "The theorems of the model it belongs to", and "A subcommand of the `kukw` command", because they need nothing outside the repository, they fail when a proof is missing, and they give every target project the same entry point.

* `kukw check-axioms <module>...` imports the given modules, which must be built, and checks the declarations of these modules and of the modules below them that they import, and the requirements declared in them. A module that none of the given modules imports is not checked, so a project names every module that its root modules do not import. The command exits with status 1 if it finds a problem.
* No checked declaration depends on an axiom other than Lean's standard ones and `sorryAx`. Such a declaration is reported where it brings in the axiom itself, not where it depends on it through another checked declaration.
* Every requirement with the decided formal level "proved" that a spec links to has a complete proof:
  * A linked theorem is its own proof.
  * A linked declaration `M.x` that is not a theorem, such as a property or an action of a Veil model `M`, belongs to the model `M`. Its proof is the set of theorems in the namespace `M`, which are checked together because the invariants of a model are proved together. At least one of them is about `M.x`: its statement uses `M.x` or a declaration in the namespace `M.x`, and it is not itself in the namespace `M.x`, as an equation lemma of `M.x` is. With Veil, `#gen_theorems` adds such theorems.
  * No theorem of the proof depends on `sorryAx`.
* A requirement that no spec links to yet is not checked, and a requirement below "proved" may have proofs that depend on `sorryAx`.

This narrows [decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md), which lets a goal that cannot be reconstructed be left as a `sorry`: in the proofs of a requirement to be proved, such a goal is proved by hand before the spec is linked to the requirement.

### Consequences

* Good, because the check reads only what the build produces, and it works the same way in any project that uses Kukw.
* Good, because a requirement to be proved whose spec has no proof, or whose proof is trusted to the SMT solver, fails the check, even though nothing appears in the source text.
* Good, because the check reuses the axioms that Lean records for each exported declaration when it builds a module, so it is fast.
* Bad, because a spec that links to a requirement to be proved cannot be merged with an incomplete proof. Its model and its proof are merged together.
* Bad, because a spec that is checked with `#check_invariants` alone has no theorems, so it must also use `#gen_theorems`.
* Bad, because the check confirms that some theorem of the model is about each linked declaration, not that the theorems prove the property. That they do is checked in review, and Veil's `veil.violationIsError` makes a failed proof an error.
* Bad, because a `sorryAx` in another part of a model also fails the requirements that link into it.
* Neutral, because the check does not compare the decided formal level with the status of the requirement.

### Confirmation

The tests of Kukw check, with a Veil model and with declarations added for the test, that the check accepts complete proofs and theorems linked directly, and that it reports an axiom of the project, `native_decide`, a proof that depends on `sorryAx`, and a linked declaration that no theorem is about.

## Pros and Cons of the Options

### Those with the decided formal level "proved"

* Good, because the formal level is in the repository, and the check needs no access to where the status is kept.
* Bad, because proofs of a requirement to be proved are merged complete.

### Those whose status says they reached "proved"

* Good, because a spec with an incomplete proof can be merged, as long as the status does not claim "proved".
* Bad, because the status is kept outside the requirement files, such as in an issue tracker, so the check depends on how a project keeps it, and needs a mapping from requirements to where their status is.

### None; the declarations that depend on `sorryAx` are only listed

* Good, because it never blocks a merge.
* Bad, because it leaves the formal level "proved" to review, which is what the check is for.

### The theorems of the model it belongs to

* Good, because the verification conditions of a model are proved together, and a theorem about one property may depend on the others.
* Bad, because a `sorryAx` anywhere in the model fails every requirement that links into it.

### The theorems whose names contain its name

* Good, because it is precise for a single property.
* Bad, because it depends on Veil's names, and it misses the verification conditions of the other properties that its proof depends on.

### The linked declaration only

* Good, because it is simple.
* Bad, because a property is a definition, so the check finds nothing to fail on and always passes.

### A subcommand of the `kukw` command

* Good, because it is the same entry point in every project, and later checks of the status of requirements can use it too.
* Bad, because the modules have to be built before it runs.

### A Lean command, written in a module that imports the modules to check

* Good, because it runs when the project is built.
* Bad, because every package needs a module that imports all of its modules only for the check.
