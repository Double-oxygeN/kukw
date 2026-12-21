---
status: proposed
date: 2026-12-21
---

# Record the judgment of the artifacts of a criterion with an interactive command

## Context and Problem Statement

The machines check only part of what a verification level claims.
A test runner shows that the tests pass, Veil that a model check passes, and Lean that a proof is complete, but none of them shows that the tests, the properties or the theorems state what the acceptance criterion means, or that the implementation follows the spec.
0073, "Leave the actions that a model check never enables to review", and 0074, "Leave mutations of a Veil model to review", leave part of this to review.
A review happens in the head of a human and cannot be observed; only what it leaves can be.
A record that asks for text, such as an observation for each criterion, can be filled with reasons made up or copied from a similar case, and a check that the text is there passes with nothing checked.
This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115), raised in the clarification of [#94](https://github.com/Double-oxygeN/kukw/issues/94).
What must a review of the artifacts of a criterion leave, so that a wrong or missing review can be found later?

## Decision Drivers

* The load of a review is lowered by a mechanism: fewer and smaller judgments, and only what changed since the last one. A review with a high load misses more.
* A record shows that a person judged, and cannot be made without judging, as far as a mechanism can make sure of it.
* A record holds no text that the reviewer writes.
* The rule holds for every target project, not only for one whose pull requests are reviewed by a person.

## Considered Options

* An interactive command of Kukw presents questions to answer with yes or no, one at a time, and writes a signed record of the criterion when every answer is yes
* A person writes and signs a list of the criteria that were judged, without a command that asks the questions
* A person writes an observation for each criterion
* Kukw shows the artifacts of each criterion for review, and records nothing about the review

## Decision Outcome

Chosen option: "An interactive command of Kukw presents questions to answer with yes or no, one at a time, and writes a signed record of the criterion when every answer is yes", because specific questions can be refuted later, one question at a time lowers the load of each judgment, and a record that only the command writes, signed with the key of a person who is allowed to judge, cannot be made from outside the command with a key that is not allowed.

- The questions depend on the verification level of the criterion. They take over the review checklist of a Veil model in [docs/formal-base.md](../formal-base.md#ears-and-veil), and extend it to `tested` and `proved`. Once the command has the questions, the checklist is not kept in the document: the document refers to the questions.
- A "no" writes nothing, and the command prints the question where it stopped.
- By default, the command presents only the criteria that have no current judgment; with an option, it also presents the criteria that were already judged.
- The command can be run in any step of the cycle, such as right after a spec or a test is written. Validation needs the judgment of each criterion of the requirement to be current. Whether a project judges each artifact in its step or all of them before validation is the project's choice.
- The questions, the command and its options are stated by the requirement of [#117](https://github.com/Double-oxygeN/kukw/issues/117). What a judgment covers and when it stops counting are decided in 0076, "Judge the artifacts of each criterion together, with a fingerprint of each". How a record is signed is decided in 0079, "Sign a judgment with SSH and verify it with ssh-keygen against one list of the project", and its form and place in 0080, "Keep one TOML file of fingerprints for each judged criterion in reviews/".
- How the judgment fits into validation is described in [docs/vision.md](../vision.md#validation).

### Consequences

* Good, because a judgment is a set of answers to specific questions, so a finding later can be traced to the question that missed it.
* Good, because a person judges only what changed since the last judgment.
* Good, because the review of a project does not depend on how it reviews pull requests.
* Bad, because a signature shows that the record was made with an allowed key, not that its holder read the artifacts. An agent that can use the key in the same session can still sign.
* Bad, because questions whose answer a machine could check, such as the expected result of a test given without seeing the test, are still answered by a person. They are followed up in [#119](https://github.com/Double-oxygeN/kukw/issues/119).

## Pros and Cons of the Options

### An interactive command of Kukw presents questions to answer with yes or no, one at a time, and writes a signed record of the criterion when every answer is yes

* Good, because each question is small and can be refuted.
* Good, because the record holds no text that could be made up.
* Bad, because Kukw has to provide the command and keep its questions.

### A person writes and signs a list of the criteria that were judged, without a command that asks the questions

* Good, because Kukw provides only the check of the list.
* Bad, because nothing presents the questions, so a judgment can be signed without being made, and the load of a judgment is as high as without a mechanism.

### A person writes an observation for each criterion

* Good, because the record says what the person saw.
* Bad, because an observation can be made up or copied from a similar case, and a check that it is there checks nothing.

### Kukw shows the artifacts of each criterion for review, and records nothing about the review

* Good, because `kukw show-requirements` already shows the links and the formal definitions of each criterion.
* Bad, because a missing or wrong review leaves no trace, and nothing shows which artifacts changed since they were last reviewed.
