---
status: accepted
date: 2026-12-21
---

# Keep the judgments of the criteria of a requirement in one TOML file in reviews/

## Context and Problem Statement

0075, "Record the judgment of the artifacts of a criterion with an interactive command", has the command write a signed record when every answer is yes. The record is written by the command and not edited by hand.
0076, "Judge the artifacts of each criterion together, with a fingerprint of each", has one judgment for each criterion, with a fingerprint of the requirement and of each linked artifact. A change of the implementation linked to the requirement makes the judgments of all its criteria stop counting.
0079, "Sign a judgment with SSH and verify it with ssh-keygen against one list of the project", verifies the signature against one allowed signers file of the project.
The formal base is a Lean package; `formalDir` in `kukw.config.toml` sets its directory.
A requirement has several criteria, so a project has several times as many criteria as requirements.
This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115).
What form does a record have, what does it hold, and where are the records and the allowed signers file kept?

## Decision Drivers

* A project does not keep a file for each criterion: the number of files grows with the criteria.
* Judgments of different requirements, made in different branches, do not conflict when they are merged.
* A record is data written by a command, not a declaration of the formal base.
* A record does not depend on git.
* The place is set like the directory of the formal base.

## Considered Options

* A TOML file for each requirement, with a table for each judged criterion that holds its fingerprints and its signature, in a directory `reviews/` at the root of the project that `kukw.config.toml` can change, which also holds the allowed signers file
* A TOML file for each criterion
* A TOML file for each area
* One TOML file for the project
* The file of a requirement, whose tables also hold a copy of the text that was judged
* The file of a requirement, whose tables also hold the commit that was judged
* A JSON file for each requirement
* A directory inside the formal base, or a hidden directory such as `.kukw/reviews/`
* A declaration in the formal base

## Decision Outcome

Chosen option: "A TOML file for each requirement, with a table for each judged criterion that holds its fingerprints and its signature, in a directory `reviews/` at the root of the project that `kukw.config.toml` can change, which also holds the allowed signers file", because a file for each requirement keeps the number of files to the number of requirements and keeps judgments of different requirements apart when they are merged, TOML is the form of `kukw.config.toml`, a record of hashes does not depend on git, and a directory of its own keeps data that is not Lean out of the formal base.

- The file of a requirement is kept as `<ID of the requirement>.toml` in the directory. It is written when a criterion of the requirement is judged for the first time.
- The table of a criterion is the record of its judgment. It holds the name of the criterion, its verification level, the fingerprints, the person who signed, and the signature. It holds no answers: a record is written only when every answer is yes.
- Each table is signed on its own, and what it signs includes the ID of the requirement and the name of the criterion. A judgment of one criterion changes only its own table, and a table moved to another file or criterion does not verify.
- The command writes the tables in the order of the names of the criteria, and rewrites only the table of the criterion that it judged. Judgments of different criteria of a requirement, made in different branches, change different tables, which a merge keeps apart unless the tables are next to each other. A conflict between two tables is resolved by keeping both.
- The name of the setting, the form of a table, and the name of the allowed signers file are stated by the requirement of the command of 0075, [#117](https://github.com/Double-oxygeN/kukw/issues/117).

### Consequences

* Good, because a project has as many files of records as requirements with a judgment, not as many as criteria.
* Good, because two branches that judge different requirements change different files.
* Good, because the criteria whose judgments stop counting together, when the implementation of their requirement changes, are judged again in one file.
* Good, because a record is small and does not depend on git.
* Bad, because two branches that judge criteria of the same requirement can conflict when the tables they change are next to each other, and the conflict is resolved by hand.
* Bad, because a record shows which artifacts changed since the judgment, but not what changed in them: a person finds the change with other tools, such as the history of the project.
* Bad, because a project has one more directory at its root.

## Pros and Cons of the Options

### A TOML file for each requirement, with a table for each judged criterion that holds its fingerprints and its signature, in a directory `reviews/` at the root of the project that `kukw.config.toml` can change, which also holds the allowed signers file

* Good, because records and the keys that sign them are kept together, apart from the formal base.
* Good, because the records of a requirement are read together, as `kukw show-requirements` shows a requirement with its criteria.
* Bad, because the change since the last judgment is not in the record.

### A TOML file for each criterion

* Good, because two branches that judge different criteria never conflict.
* Bad, because a project keeps a file for each criterion, and a directory for each requirement to hold them.

### A TOML file for each area

* Good, because a project has fewer files.
* Bad, because two branches that judge different requirements of an area can conflict.

### One TOML file for the project

* Good, because a project has one file of records.
* Bad, because almost any two branches that judge criteria conflict.

### The file of a requirement, whose tables also hold a copy of the text that was judged

* Good, because the command can show what changed since the last judgment, without git.
* Bad, because a record holds a copy of every linked artifact, and becomes large.

### The file of a requirement, whose tables also hold the commit that was judged

* Good, because the record stays small and the change can be shown.
* Bad, because it depends on git, and a squash merge removes the commit that it names.

### A JSON file for each requirement

* Neutral, because it holds the same as TOML.
* Bad, because a project already reads and writes TOML for Kukw.

### A directory inside the formal base, or a hidden directory such as `.kukw/reviews/`

* Good, because a project has no new directory at its root.
* Bad, because the formal base is a Lean package, and a hidden directory keeps the records out of sight of a review.

### A declaration in the formal base

* Good, because Lean checks its form.
* Bad, because a record is written by a command, not by hand, and the declarations of several criteria in one module conflict when they are merged.
