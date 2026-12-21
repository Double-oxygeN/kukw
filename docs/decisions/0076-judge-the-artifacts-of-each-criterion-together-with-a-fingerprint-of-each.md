---
status: proposed
date: 2026-12-21
---

# Judge the artifacts of each criterion together, with a fingerprint of each

## Context and Problem Statement

0075, "Record the judgment of the artifacts of a criterion with an interactive command", has a person judge the artifacts of an acceptance criterion: its tests, the spec declarations linked to it, and the implementation linked to its requirement and to those declarations.
A judgment holds only for the content that was judged: a change to the requirement or to an artifact can make it wrong.
Some questions are about one artifact, such as whether a property states the response of the criterion, and some are about the artifacts of a criterion together, such as whether its tests set up its condition.
This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115).
What does one judgment cover, and when does it stop counting?

## Decision Drivers

* A person judges again only what changed since the last judgment, and sees which artifacts changed.
* Questions about the artifacts of a criterion together have a place.
* A judgment stops counting when what it judged changes, including the implementation.
* An update of Kukw does not ask for every judgment again.

## Considered Options

* One judgment for each criterion, which keeps a fingerprint of the requirement and of each artifact linked to the criterion
* One judgment for each pair of a criterion and an artifact

## Decision Outcome

Chosen option: "One judgment for each criterion, which keeps a fingerprint of the requirement and of each artifact linked to the criterion", because it has a place for the questions about the artifacts of a criterion together, and the fingerprint of each artifact still shows which of them changed.

- A fingerprint is a hash of the content at the time of the judgment. The artifacts include the implementation linked with `implements` and `follows`: when its code changes, the criterion is judged again.
- A judgment counts while every fingerprint matches the current content and the artifacts linked to the criterion are the ones that the record has fingerprints of. It stops counting when the content of the requirement or of a linked artifact changes, and when an artifact is linked to the criterion or unlinked from it. It does not stop counting when a newer version of Kukw changes the questions.
- What the fingerprint of linked code covers is decided in 0077, "Fingerprint the code of a trace link from its comment to the next one at the same or a lesser indentation", and what the fingerprint of a spec declaration covers in 0078, "Fingerprint a spec declaration by its source text, recorded when the formal base is built".
- The rules are stated by the requirement of the command of 0075, [#117](https://github.com/Double-oxygeN/kukw/issues/117).

### Consequences

* Good, because the command can show, for a criterion to judge again, which artifacts changed.
* Good, because an update of Kukw keeps the judgments.
* Bad, because a change to one artifact asks for the whole criterion to be judged again, also the questions about the artifacts that did not change.
* Bad, because `implements` names a requirement, not a criterion: the implementation linked to a requirement is an artifact of each of its criteria, so a change to its code asks for every criterion of the requirement to be judged again.
* Bad, because a judgment made with the questions of an older version of Kukw keeps counting after the questions change.
* Bad, because code that a linked artifact uses outside what its fingerprint covers, such as a helper of a test, can change without the judgment stopping to count. Only an adapter that follows the dependencies of the code could find it ([#17](https://github.com/Double-oxygeN/kukw/issues/17)).

## Pros and Cons of the Options

### One judgment for each criterion, which keeps a fingerprint of the requirement and of each artifact linked to the criterion

* Good, because the questions about the artifacts of a criterion together are asked once, with all of them.
* Neutral, because the fingerprints are kept for each artifact, so the record is as detailed as with a judgment for each pair.
* Bad, because a change to one artifact asks for the whole criterion again.

### One judgment for each pair of a criterion and an artifact

* Good, because only the changed artifact is judged again.
* Bad, because a question about the artifacts of a criterion together, such as whether its tests set up its condition, belongs to no single pair.
