---
status: accepted
date: 2026-12-09
---

# Withdraw a requirement with a declaration that keeps its ID

## Context and Problem Statement

[Decision 0002](0002-write-requirements-as-lean-declarations.md) declares clarified requirements as Lean declarations, and an ID is never changed or reused.
A requirement may turn out to be wrong or no longer needed after it is clarified.
Kukw sees only the requirements that are declared now, so if a requirement is simply deleted, nothing records that its ID was used, and the next requirement of its area can get the same ID.
A model of the IDs of requirements in Veil, with an action that deletes a declaration, finds this as a counterexample.

How is a clarified requirement withdrawn, so that its ID is never declared again?

## Decision Drivers

* An ID that was used is never declared again, and Kukw can tell the next ID of an area from the declarations alone.
* The content of a withdrawn requirement does not stay among the requirements, so that nothing is linked to it or mistaken for a requirement.
* Lean and the commands of Kukw reject a mistake when the requirements are built, as they do for requirements ([decision 0002](0002-write-requirements-as-lean-declarations.md)).
* The record works for every target project, without a particular issue tracker or version control system.

## Considered Options

* A withdrawal declaration that replaces the requirement
* A field of the requirement that marks it as withdrawn
* The highest number used, recorded in the declaration of the area
* Deleting the requirement, with its history kept by version control

## Decision Outcome

Chosen option: "A withdrawal declaration that replaces the requirement", because it removes the content of the requirement and still records its ID where Lean and Kukw see it.

* A requirement is withdrawn by replacing its declaration with `withdrawn_requirement <ID>` of the module `Kukw.Requirement`, whose doc comment gives the reason:

  ```lean
  /-- Replaced by CORE_005, which covers both cases. -/
  withdrawn_requirement CORE_002
  ```

* The withdrawal is declared in the module that declares the area of the ID. The command rejects it in another module, an ID that is already withdrawn, an ID that is declared as a requirement, an ID of another form or of an area that is not declared, and a withdrawal without a reason.
* The withdrawal declares a constant named after the ID, as a requirement does. So Lean rejects a module that imports both a requirement and a withdrawal of the same ID, even if no single module declares both.
* `requirement` rejects an ID that is withdrawn, and `formalizes` rejects a link to a withdrawn requirement. The links in comments to a withdrawn requirement (`-- kukw: implements` and `-- kukw: tests`) are removed with it; they are not checked when the code is built ([decision 0004](0004-link-specs-with-a-command-and-lean-code-with-comments.md)).
* The next ID of an area counts the withdrawn IDs: its number is the highest number among the IDs of the area that are declared or withdrawn, plus one.
* A withdrawal is never removed, and a requirement leaves its module only by being withdrawn. Kukw cannot detect a violation of either rule, so the guarantee that an ID is never declared again holds only as long as they are followed.
* An ID that was never declared may be withdrawn. It only uses up its number.

Decision 0002 stays accepted. This record adds withdrawals to the declarations it describes, and the IDs that its commands reject.

### Consequences

* Good, because an ID that was used stays known to Lean and Kukw, so it is rejected when it is declared again and counted for the next ID.
* Good, because the content of a withdrawn requirement is removed, and a link to it fails when the spec is built.
* Good, because the reason for a withdrawal stays next to its ID.
* Bad, because a withdrawal that is removed, or a requirement that is deleted without one, cannot be detected.
* Bad, because the modules of requirements keep a declaration for every withdrawn ID.

### Confirmation

The commands check the rules above when the requirements are built, and their tests cover each rule that they check.
Review checks that no withdrawal is removed and that no requirement is deleted without one.

## Pros and Cons of the Options

### A withdrawal declaration that replaces the requirement

* Good, because the ID is recorded where Lean and Kukw see it, and the content is removed.
* Bad, because removing the withdrawal itself is not detected.

### A field of the requirement that marks it as withdrawn

* Good, because nothing new has to be declared.
* Bad, because the content of the withdrawn requirement stays among the requirements, and every reader of requirements has to skip it.

### The highest number used, recorded in the declaration of the area

* Good, because the area alone tells the next number.
* Bad, because the number has to be updated by hand for every requirement, and the record does not say which IDs were withdrawn or why.

### Deleting the requirement, with its history kept by version control

* Good, because nothing stays in the modules.
* Bad, because Kukw does not see the history, so it cannot reject an ID that was used or count it for the next ID.
