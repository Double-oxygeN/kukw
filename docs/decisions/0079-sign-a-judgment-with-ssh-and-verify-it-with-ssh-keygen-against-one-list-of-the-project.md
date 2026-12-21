---
status: accepted
date: 2026-12-21
---

# Sign a judgment with SSH and verify it with ssh-keygen against one list of the project

## Context and Problem Statement

0075, "Record the judgment of the artifacts of a criterion with an interactive command", has the command sign the record of a judgment with the key of a person who is allowed to judge, so that a record made outside the command with a key that is not allowed is found.
A signed commit does not carry the signature of the author into the history of every project: a squash merge replaces the commits of a branch, and the commit that it makes may be signed by the host of the repository, not by the author.
A FIDO key, which would show that its holder was present, is not required.
The formal base names no owner for each requirement.
This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115).
How is a record signed, how is the signature verified, and against which keys?

## Decision Drivers

* The signature is part of the record, and survives any way of merging.
* The keys that are allowed to judge are listed by the project, in its repository.
* Kukw implements no cryptography of its own.

## Considered Options

* An SSH signature made with `ssh-keygen -Y sign` in a namespace of Kukw and embedded in the record, verified by Kukw with `ssh-keygen -Y verify` as an external command against one OpenSSH allowed signers file of the project
* The same signature, verified by Kukw itself
* The signature of the commit that adds the record

## Decision Outcome

Chosen option: "An SSH signature made with `ssh-keygen -Y sign` in a namespace of Kukw and embedded in the record, verified by Kukw with `ssh-keygen -Y verify` as an external command against one OpenSSH allowed signers file of the project", because the signature stays with the record, an allowed signers file is the form that OpenSSH already reads, and Kukw relies on OpenSSH for the cryptography.

- The project has one allowed signers file for all its requirements. Where it is kept is decided in 0080, "Keep the judgments of the criteria of a requirement in one TOML file in reviews/".
- The rules are stated by the requirement of the command of 0075, [#117](https://github.com/Double-oxygeN/kukw/issues/117).

### Consequences

* Good, because a record that was edited by hand, or signed with a key that the project does not allow, fails the verification.
* Good, because a person uses a key that they already have for SSH or for signing commits.
* Bad, because verifying a record needs `ssh-keygen` of OpenSSH, in a version that supports `-Y`.
* Bad, because every allowed key may judge every requirement: the list does not say who owns which requirement.
* Bad, because a signature shows that the record was made with an allowed key, not that its holder read the artifacts or was present.

## Pros and Cons of the Options

### An SSH signature made with `ssh-keygen -Y sign` in a namespace of Kukw and embedded in the record, verified by Kukw with `ssh-keygen -Y verify` as an external command against one OpenSSH allowed signers file of the project

* Good, because OpenSSH does the cryptography, and the namespace keeps a signature made for something else from passing.
* Bad, because Kukw depends on an external command.

### The same signature, verified by Kukw itself

* Good, because Kukw needs no external command to verify.
* Bad, because Kukw has to implement and keep the verification of SSH signatures in Lean.

### The signature of the commit that adds the record

* Good, because no signature is kept in the record.
* Bad, because a squash merge replaces the commit and its signature, and it ties the record to git.
