---
status: accepted
date: 2026-12-16
---

# Keep each decision record to one current choice

## Context and Problem Statement

The decision records of Kukw held the detailed rules that follow from their choices, and many of these rules were also acceptance criteria of requirements or rules in `CONTRIBUTING.md`.
So when such a rule changed, a new record had to replace a part of an earlier one, which stayed accepted for the rest and did not point to the new one.
By the end of v0.2, four records replaced parts of six earlier ones, and a reader of an earlier record alone read rules that no longer held.
The documents linked to the records to justify their rules, so the current rules could only be put together by reading every later record ([#91](https://github.com/Double-oxygeN/kukw/issues/91)).

How are decision records written and kept?

## Decision Drivers

* Every record that a reader finds in `docs/decisions/` holds as written.
* Each rule is stated once, where it applies: the behavior of Kukw in its requirements, the form of the formal base in [docs/formal-base.md](../formal-base.md), and the development of this repository in [CONTRIBUTING.md](../../CONTRIBUTING.md).
* A change to a rule that follows from a choice does not need a new record; a change to the choice does.
* The reasons for past choices can still be found.

## Considered Options

* One current choice per record; a superseded record is deleted, and the documents do not cite records
* Records with their detailed rules, replaced in part, as before
* One choice per record; a superseded record stays with the status `superseded by ADR-NNNN`
* One record per topic, with every choice of the topic

## Decision Outcome

Chosen option: "One current choice per record; a superseded record is deleted, and the documents do not cite records", because it is the only option in which every record in the directory holds as written and no rule is stated twice, while git keeps the history of every record.

* A record decides one question among its considered options. It states the context, the drivers, the options, the chosen option with its reasons, and the consequences, at the level of the choice. It names the requirements, documents and sections that state the rules following from it, without restating them.
* When a choice changes, a new record decides it, names the record it supersedes, and the same pull request deletes that record. A record is never replaced in part.
* The other documents of the repository state their rules themselves, and neither link to records nor cite their numbers. Why a rule is as it is can be found from the history of the rule, through the pull request and the record that changed it.

The rules on numbering, status and review are in [CONTRIBUTING.md](../../CONTRIBUTING.md#decisions).

### Consequences

* Good, because every record in the directory holds, and no chain of records has to be followed.
* Good, because a rule that follows from a choice, such as a criterion of a requirement, changes in one place, without a record.
* Good, because one current choice per record is one decision that Kukw could track, if the records are moved into its own format later.
* Bad, because the reasons for superseded choices, and the details that the records used to state, are found only in the history of the repository.
* Bad, because a question with several parts becomes several short records.
* Neutral, because a document no longer links a rule to the record behind it, and the reader follows the history instead.

### Confirmation

Review checks that a new record decides one choice, names where its rules are stated, and deletes the record it supersedes, and that no other document links to a record.

## Pros and Cons of the Options

### One current choice per record; a superseded record is deleted, and the documents do not cite records

* Good, because the directory shows only what holds.
* Bad, because a superseded record is read in the history, not in the directory.

### Records with their detailed rules, replaced in part, as before

* Good, because a record holds everything about its decision.
* Bad, because a change to a detail needs a new record, and a reader of an earlier record reads rules that no longer hold.

### One choice per record; a superseded record stays with the status `superseded by ADR-NNNN`

* Good, because a superseded record can be read in the directory.
* Bad, because records that no longer hold stay beside those that do, and the documents keep their links to them.

### One record per topic, with every choice of the topic

* Good, because there are fewer records.
* Bad, because a change to one choice supersedes the whole record, or replaces a part of it.

## More Information

This record was made when all records were rewritten at once, in [#91](https://github.com/Double-oxygeN/kukw/issues/91): the records `0001` to `0015` before it were replaced by the records `0001` to `0050`, each holding one of the choices that still held.
A record number in an Issue, a pull request or a commit before that change refers to the records as they were before it, which are read in the history of the repository.
