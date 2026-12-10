---
status: accepted
date: 2026-12-10
---

# Validate a requirement against its intent, and send it back by the cause of the failure

## Context and Problem Statement

The [Kukw cycle](../vision.md#the-kukw-cycle) ends with running and validation, and a requirement reaches the stage "validated" when its behavior is confirmed in the running system.
The cycle did not say what validation checks, who does it, where its result goes, or how a requirement goes back when validation finds that it is not what was wanted.

Kukw's first requirements were validated by hand ([#24](https://github.com/Double-oxygeN/kukw/issues/24)).
For `REQ_002` ([#33](https://github.com/Double-oxygeN/kukw/issues/33)), every acceptance criterion was run in Kukw's own formal package and in a throwaway project, and the result was recorded with the requirement.
For `REQ_001` ([#32](https://github.com/Double-oxygeN/kukw/issues/32)), every criterion held, and the requirement was still not accepted.
One criterion said that `kukw next-id` is run in the formal package, which contradicts [decision 0003](0003-keep-requirements-and-specs-in-a-formal-package.md#location).
The mismatch passed clarification, the spec, the implementation and their reviews unnoticed, because the model does not describe where the command runs, and the tests checked the criterion as written.
The requirement was sent back to clarification, changed, implemented again and validated again ([#40](https://github.com/Double-oxygeN/kukw/issues/40)).
Validation also found behavior that no criterion covers ([#44](https://github.com/Double-oxygeN/kukw/issues/44), [#45](https://github.com/Double-oxygeN/kukw/issues/45)). It was recorded as feedback, and the requirements were accepted, without a rule that said whether such a finding sends a requirement back.

What does validation check, who decides its result, and how does a requirement go back when validation, or a later finding, shows that the requirement, its spec or its implementation is wrong?

## Decision Drivers

* Validation finds what the earlier steps cannot find: a requirement whose criteria all hold and that is still not what was intended.
* A stage that a requirement has reached stays true: a validated requirement meets every one of its acceptance criteria in the running system.
* A finding goes back as far as its cause, as the cycle already prescribes for counterexamples, failed proofs and failing tests, and no further.
* Humans own the requirements and approve the decisions; agents assist ([principle 7](../vision.md#humans-decide-agents-assist)).
* An ID is never changed or reused ([decision 0002](0002-write-requirements-as-lean-declarations.md)), and a requirement that is no longer wanted is withdrawn ([decision 0007](0007-withdraw-a-requirement-with-a-declaration-that-keeps-its-id.md)).
* The rules work for every target project, without a particular issue tracker or version control system.

## Considered Options

What validation checks:

* The acceptance criteria in the running system, and the requirement against its intent and the accepted decisions it touches
* The acceptance criteria in the running system only

Who decides the result:

* An agent may run the checks and draft the record; the owner of the requirement decides
* The owner of the requirement does all of it
* An agent decides when every criterion holds

How a requirement goes back when the requirement itself is wrong or incomplete, also after it was validated:

* Back to clarification under the same ID
* Always a new requirement with a new ID, and the validated requirement stays as it is

The stage of a requirement whose criterion does not hold because the implementation or the tests are wrong:

* Back to "implemented" until it is fixed and validated again
* Unchanged; the defect is tracked on its own

The stage of a requirement while the cause of a finding is not known:

* Back to "implemented" if a criterion does not hold, otherwise unchanged, until the cause is known
* Unchanged until the cause is known
* Back to "implemented" until the cause is known

When the formal level of a requirement that goes back is lowered:

* By the change to the requirement or the spec, to the level that the specs reach; at once when the spec does not match the requirement
* Only by the change to the requirement or the spec
* At once when the requirement goes back, until the change shows that the specs still reach the level

Whether clarification checks the acceptance criteria against the accepted decisions the requirement touches:

* Check them, and list the decisions with the requirement
* Check them, without a list
* No check during clarification

## Decision Outcome

Chosen options: "The acceptance criteria in the running system, and the requirement against its intent and the accepted decisions it touches", "An agent may run the checks and draft the record; the owner of the requirement decides", "Back to clarification under the same ID", "Back to 'implemented' until it is fixed and validated again", "Back to 'implemented' if a criterion does not hold, otherwise unchanged, until the cause is known", "By the change to the requirement or the spec, to the level that the specs reach; at once when the spec does not match the requirement", and "Check them, and list the decisions with the requirement", because validation then checks what no earlier step checks, its result is decided by the person who owns the requirement, a stage or a formal level that a requirement has reached stays true, and a mismatch with an accepted decision is looked for before the spec is written and again when the requirement is validated.

This record decides the cycle for every target project, Kukw included.

### Validation

Validation starts once a requirement has the stage "implemented", that is, once its implementation and tests exist and it has reached its decided formal level.

* **What it checks.** Each acceptance criterion is checked in the running system, by using it as a user of the requirement would, not by running the tests. The statement and the criteria are then checked against the intent of the requirement and against the accepted decisions that it touches, as listed during clarification.
* **Who.** An agent, or anyone working on the project, may run the checks and draft the record. The owner of the requirement decides whether it is accepted.
* **The record.** The result is recorded where the project tracks the status of its requirements: the version of the system that was validated, what was observed for each criterion, and the verdict. Observations that no criterion covers are recorded with it, each with where it is followed up.
* **Accepted.** The requirement reaches the stage "validated". It is done when it has also reached its decided formal level.

### The way back

A finding, from validation or later, goes back by its cause:

| Cause | Stage of the requirement | Then |
| --- | --- | --- |
| The requirement is wrong or incomplete: a criterion that does not state the intent, a criterion that contradicts an accepted decision, or behavior that the owner wants and no criterion states. It applies also when every criterion holds and the owner does not accept the requirement. | Back to "clarified", also when it was validated. | The requirement is clarified again and changed under the same ID. Clarification may instead split off a behavior that is separate from the requirement as a new requirement, or withdraw the requirement. The steps after clarification are repeated for what the change makes stale, and the requirement is validated again. |
| The spec does not match the requirement. | Back to "clarified", also when it was validated. | The spec is changed, model checking and proofs are repeated, and the implementation and tests follow where the change makes them stale. The requirement is validated again. |
| The implementation or the tests do not match the requirement or the spec, so that a criterion does not hold. | Back to "implemented", also when it was validated. | The implementation or the tests are fixed, and the requirement is validated again. |
| The cause is not known yet. | Back to "implemented" if a criterion does not hold; otherwise unchanged. | The cause is found, and the requirement follows the row of that cause. |
| An observation that no criterion covers, and that the owner does not want stated in the requirement. | Unchanged. | It is fixed as a defect, or becomes a new requirement. |

* A requirement that goes back no longer counts as done.
* The formal level that the requirement has reached is set by the change to the requirement or the spec, to the level that the specs reach for the changed requirement: it stays when the change does not touch what the specs formalize. When the spec does not match the requirement, the level that it claimed does not hold, so it is lowered at once to the level that the specs still reach, when the requirement goes back.
* The spec is never weakened to make a check pass, as the cycle already prescribes.

### Clarification

During clarification, the acceptance criteria are checked against the accepted decisions of the project that the requirement touches, and those decisions are listed with the requirement, where it is clarified.
Validation checks the requirement against the same list.

### Consequences

* Good, because validation is a step of its own, with a defined result, and it checks the intent and the accepted decisions, which no model check, proof or test checks.
* Good, because "validated" always means that every criterion holds in the running system, and the stage shows how far back a finding sent the requirement.
* Good, because the ID and the history of a requirement stay in one place when the requirement is corrected.
* Good, because a mismatch with an accepted decision, such as that of `REQ_001`, is looked for before the spec is written.
* Bad, because a requirement that was done can go back, so "done" is not final.
* Bad, because validation by hand takes time, and its record is written by hand.
* Neutral, because the list of decisions is natural-language text that Kukw does not check.

### Confirmation

Review checks that each requirement that reaches the stage "validated" has a record of its validation, and that each finding moves the requirement to the stage that its cause gives.

## Pros and Cons of the Options

### What validation checks

#### The acceptance criteria in the running system, and the requirement against its intent and the accepted decisions it touches

* Good, because it finds a requirement whose criteria all hold and that is still not what was intended, as `REQ_001` was.
* Bad, because a judgment of the intent cannot be made by a machine.

#### The acceptance criteria in the running system only

* Good, because the check is mechanical and could be automated.
* Bad, because it repeats what the tests already check, and would have accepted `REQ_001` as it was.

### Who decides the result

#### An agent may run the checks and draft the record; the owner of the requirement decides

* Good, because the mechanical part is done by an agent, and the judgment of the intent stays with the owner, as principle 7 says.

#### The owner of the requirement does all of it

* Good, because nothing is delegated.
* Bad, because the owner spends time on running each criterion by hand.

#### An agent decides when every criterion holds

* Bad, because the intent is the owner's, and an agent that accepts every requirement whose criteria hold would have accepted `REQ_001`.

### How a requirement goes back when the requirement itself is wrong or incomplete

#### Back to clarification under the same ID

* Good, because the ID that specs, implementation and tests link to stays, and the history of the requirement stays in one place.
* Good, because clarification may still split off a separate behavior as a new requirement.
* Bad, because a requirement that was done is reopened.

#### Always a new requirement with a new ID, and the validated requirement stays as it is

* Good, because a validated requirement is never changed.
* Bad, because a correction of one criterion needs a new requirement and the withdrawal or the coexistence of the old one, and links move to a new ID.

### The stage of a requirement whose criterion does not hold because the implementation or the tests are wrong

#### Back to "implemented" until it is fixed and validated again

* Good, because "validated" stays true: every criterion of a validated requirement holds.
* Bad, because the stage changes more often.

#### Unchanged; the defect is tracked on its own

* Good, because the stage changes less often.
* Bad, because a validated requirement may have a criterion that does not hold, and the stage does not show it.

### The stage of a requirement while the cause of a finding is not known

#### Back to "implemented" if a criterion does not hold, otherwise unchanged, until the cause is known

* Good, because "validated" stays true whatever the cause turns out to be, and a requirement whose criteria all hold does not go back on a suspicion.
* Neutral, because the stage may change again when the cause is known.

#### Unchanged until the cause is known

* Bad, because a validated requirement may have a criterion that does not hold while the cause is looked for.

#### Back to "implemented" until the cause is known

* Bad, because a requirement whose criteria all hold goes back for an observation that may not concern it.

### When the formal level of a requirement that goes back is lowered

#### By the change to the requirement or the spec, to the level that the specs reach; at once when the spec does not match the requirement

* Good, because the level is set when it is known which criteria the change touches. The change to `REQ_001` in [#40](https://github.com/Double-oxygeN/kukw/issues/40) touched none, and its level stayed.
* Good, because a level that a wrong spec claimed is not shown in the meantime.

#### Only by the change to the requirement or the spec

* Good, because the level changes once.
* Bad, because a spec that does not match the requirement keeps showing a level that does not hold.

#### At once when the requirement goes back, until the change shows that the specs still reach the level

* Good, because the level never overstates what holds.
* Bad, because the level is lowered and raised again when the change does not touch the specs, which is not known when the requirement goes back.

### Whether clarification checks the acceptance criteria against the accepted decisions the requirement touches

#### Check them, and list the decisions with the requirement

* Good, because the check is made before the spec, when a change costs least, and the list tells validation and review what to check against.
* Bad, because the list is written by hand and can be incomplete.

#### Check them, without a list

* Good, because nothing more is written.
* Bad, because validation and review cannot see which decisions were checked.

#### No check during clarification

* Bad, because a mismatch is found only at validation, after the spec, the proofs and the implementation, as for `REQ_001`.
