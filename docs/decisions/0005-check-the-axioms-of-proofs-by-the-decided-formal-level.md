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
Veil adds the proofs of the verification conditions of a model to the environment as theorems only with `#gen_theorems`, such as `M.initializer_p` and `M.act_p` for the initializer, an action `act` and a property `p` of a model `M`.
It also adds many other theorems to the namespace of the model, such as equation lemmas, whether or not the properties are proved.
They mention the properties, the actions, and other definitions of the model whose value is a proposition, such as its initial condition, its transition relation and its ghost relations.
An action is a transition of the system, not a statement: it has no proof of its own, and appears in proofs only as part of the verification conditions of the properties it preserves.
The record of which properties a Veil model has is kept where only code that runs while elaborating can read it.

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

What a requirement to be proved is linked to, and what counts as its proof:

* Only the theorems that prove it, which are its proof
* Properties, whose proof is the theorems of their model that are about them
* Any declaration; the proof is the theorems of the models it belongs to
* The linked declarations, which are the proof whatever they are

How the check is run:

* A subcommand of the `kukw` command
* A Lean command, written in a module that imports the modules to check

## Decision Outcome

Chosen options: "Those with the decided formal level 'proved'", "Only the theorems that prove it, which are its proof", and "A subcommand of the `kukw` command", because they need nothing outside the repository, they fail when a proof is missing without guessing which theorems are a proof, the links of a requirement to be proved point to exactly what is proved, and they give every target project the same entry point.

* `kukw check-axioms <module>...` imports the given modules, which must be built, and checks the declarations of these modules and of the modules below them that they import, and the requirements declared in the imported modules. A module that none of the given modules imports is not checked, so a project names every module that its root modules do not import. The command exits with status 1 if it finds a problem.
* No checked declaration depends on an axiom other than Lean's standard ones and `sorryAx`. Such a declaration is reported where it brings in the axiom itself, not where it depends on it through another checked declaration.
* Every requirement with the decided formal level "proved" that a spec links to is linked only to theorems, and none of them depends on `sorryAx`. The linked theorems are its proof. A link to a property, an action or any other definition is an error. With Veil, the theorems are those that `#gen_theorems` adds for the verification conditions of the properties that formalize the requirement, or theorems proved by hand. The axioms of a theorem include those of every declaration it depends on, so a `sorry` anywhere in the proof is found.
* A requirement that no spec links to yet is not checked, and a requirement below "proved" may have proofs that depend on `sorryAx`.

This narrows two decisions for requirements to be proved:

* [Decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md) lets a goal that cannot be reconstructed be left as a `sorry`. In the proofs of a requirement to be proved, such a goal is proved by hand before the spec is linked to the requirement.
* [Decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md) lets `formalizes` link any declaration, such as the properties and actions of a Veil model, and links model checks and proofs through the properties they check. A requirement to be proved is linked only to the theorems that prove it; a behavior that it describes is stated as a property of the model, whose verification conditions are proved.

### Consequences

* Good, because the check reads only what the build produces, and it works the same way in any project that uses Kukw.
* Good, because a requirement to be proved whose spec has no proof, or whose proof is trusted to the SMT solver, fails the check, even though nothing appears in the source text.
* Good, because the check reuses the axioms that Lean records for each exported declaration when it builds a module, so it is fast.
* Bad, because a spec that links to a requirement to be proved cannot be merged with an incomplete proof. Its model and its proof are merged together.
* Bad, because a spec that is checked with `#check_invariants` alone has no theorems, so it must also use `#gen_theorems`.
* Bad, because the links of a requirement to be proved name one theorem for each verification condition, such as one for the initializer and one for each action, instead of the property.
* Bad, because the links of a requirement to be proved do not show which properties and actions of the model it concerns, except through the statements of the theorems.
* Bad, because the check does not confirm that the linked theorems prove the whole requirement, such as that a theorem is linked for every action. That is checked in review.
* Neutral, because the check does not compare the decided formal level with the status of the requirement.

### Confirmation

The tests of Kukw check, with Veil models and with declarations added for the test, that the check accepts the theorems that `#gen_theorems` adds and a theorem proved by hand, and that it reports an axiom of the project, `native_decide`, a linked theorem that depends on `sorryAx` directly or through another theorem, and links to a property, an action and the initial condition of a model, also of a model checked with `#check_invariants` alone.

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

### Only the theorems that prove it, which are its proof

* Good, because nothing is guessed: the check looks only at what the spec names as the proof.
* Good, because it works for any Lean code, not only for Veil models.
* Bad, because the links name one theorem for each verification condition, and whether they cover the requirement is checked in review.

### Properties, whose proof is the theorems of their model that are about them

A theorem is about a property when its statement uses the property and it is not an equation lemma of the property.

* Good, because the link names the property, which states the requirement.
* Bad, because which declarations are properties and which theorems prove them has to be guessed from their types and statements. A definition whose value is a proposition, such as the initial condition, the transition relation or a ghost relation of a Veil model, has equation lemmas that mention it whether or not anything is proved, so a link to it passes without a proof.
* Bad, because the record of which declarations are properties of a Veil model cannot be read by the `kukw` command.

### Any declaration; the proof is the theorems of the models it belongs to

* Good, because the links can show the properties and the actions that a requirement concerns.
* Bad, because an action has no proof of its own, and the equation lemmas that mention an action make a link to it pass without a proof.

### The linked declarations, which are the proof whatever they are

* Good, because it is simple.
* Bad, because a property is a definition, so the check finds nothing to fail on and always passes.

### A subcommand of the `kukw` command

* Good, because it is the same entry point in every project, and later checks of the status of requirements can use it too.
* Bad, because the modules have to be built before it runs.

### A Lean command, written in a module that imports the modules to check

* Good, because it runs when the project is built.
* Bad, because every package needs a module that imports all of its modules only for the check.
