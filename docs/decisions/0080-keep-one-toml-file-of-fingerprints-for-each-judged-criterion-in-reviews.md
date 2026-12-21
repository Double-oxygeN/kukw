---
status: proposed
date: 2026-12-21
---

# Keep one TOML file of fingerprints for each judged criterion in reviews/

## Context and Problem Statement

0075, "Record the judgment of the artifacts of a criterion with an interactive command", has the command write a signed record when every answer is yes. The record is written by the command and not edited by hand.
0076, "Judge the artifacts of each criterion together, with a fingerprint of each", has one judgment for each criterion, with a fingerprint of the requirement and of each linked artifact.
0079, "Sign a judgment with SSH and verify it with ssh-keygen against one list of the project", verifies the signature against one allowed signers file of the project.
The formal base is a Lean package; `formalDir` in `kukw.config.toml` sets its directory.
This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115).
What form does a record have, what does it hold, and where are the records and the allowed signers file kept?

## Decision Drivers

* Judgments of different criteria, made in different branches, do not conflict when they are merged.
* A record is data written by a command, not a declaration of the formal base.
* A record does not depend on git.
* The place is set like the directory of the formal base.

## Considered Options

* A TOML file for each criterion that holds the fingerprints, in a directory `reviews/` at the root of the project that `kukw.config.toml` can change, which also holds the allowed signers file
* The same file, which also holds a copy of the text that was judged
* The same file, which also holds the commit that was judged
* A JSON file for each criterion
* A directory inside the formal base, or a hidden directory such as `.kukw/reviews/`
* A declaration in the formal base

## Decision Outcome

Chosen option: "A TOML file for each criterion that holds the fingerprints, in a directory `reviews/` at the root of the project that `kukw.config.toml` can change, which also holds the allowed signers file", because a file for each criterion avoids merge conflicts, TOML is the form of `kukw.config.toml`, a record of hashes does not depend on git, and a directory of its own keeps data that is not Lean out of the formal base.

- A record is kept as `<ID of the requirement>/<name of the criterion>.toml` in the directory.
- It holds the ID of the requirement, the name of the criterion, its verification level, the fingerprints, the person who signed, and the signature. It holds no answers: a record is written only when every answer is yes.
- The name of the setting, and of the allowed signers file, are stated by the requirement of the command of 0075, [#117](https://github.com/Double-oxygeN/kukw/issues/117).

### Consequences

* Good, because two branches that judge different criteria change different files.
* Good, because a record is small and does not depend on git.
* Bad, because a record shows which artifacts changed since the judgment, but not what changed in them: a person finds the change with other tools, such as the history of the project.
* Bad, because a project has one more directory at its root.

## Pros and Cons of the Options

### A TOML file for each criterion that holds the fingerprints, in a directory `reviews/` at the root of the project that `kukw.config.toml` can change, which also holds the allowed signers file

* Good, because records and the keys that sign them are kept together, apart from the formal base.
* Bad, because the change since the last judgment is not in the record.

### The same file, which also holds a copy of the text that was judged

* Good, because the command can show what changed since the last judgment, without git.
* Bad, because a record holds a copy of every linked artifact, and becomes large.

### The same file, which also holds the commit that was judged

* Good, because the record stays small and the change can be shown.
* Bad, because it depends on git, and a squash merge removes the commit that it names.

### A JSON file for each criterion

* Neutral, because it holds the same as TOML.
* Bad, because a project already reads and writes TOML for Kukw.

### A directory inside the formal base, or a hidden directory such as `.kukw/reviews/`

* Good, because a project has no new directory at its root.
* Bad, because the formal base is a Lean package, and a hidden directory keeps the records out of sight of a review.

### A declaration in the formal base

* Good, because Lean checks its form.
* Bad, because a record is written by a command, not by hand, and the declarations of several criteria in one module conflict when they are merged.
