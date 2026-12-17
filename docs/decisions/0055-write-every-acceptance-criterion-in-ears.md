---
status: proposed
date: 2026-12-17
---

# Write every acceptance criterion in EARS

## Context and Problem Statement

An acceptance criterion of a requirement is written in free prose, with a name and, when the decided formal level is "specified" or higher, a mark.
Nothing checks that a criterion names the condition under which it applies and the response that it expects.
A criterion can leave its condition implicit, such as "in that case", or state a fact without saying what the system does when the fact does not hold.

[EARS](https://alistairmavin.com/ears/) (Easy Approach to Requirements Syntax) writes a requirement in one of a few patterns:

* Ubiquitous: "The system shall …".
* State-driven: "While …, the system shall …".
* Event-driven: "When …, the system shall …".
* Optional feature: "Where …, the system shall …".
* Unwanted behavior: "If …, then the system shall …".
* Combinations of them.

In [#67](https://github.com/Double-oxygeN/kukw/issues/67), the criteria of three requirements were rewritten in EARS twice:

* A [trial](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7572824575) that transliterated them.
* A [draft](https://github.com/Double-oxygeN/kukw/issues/67#issuecomment-7573818455) that wrote them from the intent of each requirement.

Are acceptance criteria written in EARS, and which of them?

## Decision Drivers

* Every criterion names its condition and its response, so that a missing one becomes a question to ask during clarification.
* A reviewer can compare a criterion with the property, the theorem or the test linked to it: the condition of the criterion against the antecedent of the property.
* One rule holds for every requirement and every target project.
* Criteria stay readable, and their number does not grow without need.

## Considered Options

* EARS for every criterion
* EARS for the criteria of a requirement whose decided formal level is "specified" or higher
* EARS where the author chooses it
* A setting of each project
* Free prose, as now

## Decision Outcome

Chosen option: "EARS for every criterion", because the trial found implicit conditions, unstated errors and an ambiguity in requirements of every formal level, including one whose decided formal level is "none", and because one rule for every requirement and every target project needs no setting and no second form of criteria.
The rules that follow are to be stated by the requirement that [#100](https://github.com/Double-oxygeN/kukw/issues/100) clarifies, and in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because every criterion has its condition and its response in places of their own, and clarification asks for the ones that are missing.
* Good, because a property, a theorem or a test can be compared with the condition of the criterion it is linked to, which guards against a property that holds vacuously.
* Bad, because only the shape is checked: the text of a slot can be as vague in a pattern as in free prose, and clarification still judges its content.
* Bad, because the requirements of every project are rewritten, and the syntax of `requirement` changes in a way that breaks them.
* Neutral, because the draft that wrote the criteria from the intent of their requirements kept their number about the same (21 before, 24 after, not counting 4 definitions that became criteria of behavior), while the trial that transliterated them made it grow to 30 with several responses in a criterion and to 35 with one.

## Pros and Cons of the Options

### EARS for every criterion

* Good, because every requirement is checked the same way, and the findings of the trial are made for requirements of every formal level.
* Bad, because a requirement that will never be formalized is written in the patterns too.

### EARS for the criteria of a requirement whose decided formal level is "specified" or higher

* Good, because the patterns are required where their mapping onto a spec pays off.
* Bad, because criteria have two forms, and a requirement whose formal level is raised has to be rewritten.
* Bad, because the requirements that are not formalized miss the findings that the trial made for them.

### EARS where the author chooses it

* Good, because nothing is forced into a pattern.
* Bad, because a criterion whose condition is missing is the one least likely to be written in a pattern.

### A setting of each project

* Good, because each project chooses.
* Bad, because the rules of the formal base would differ between projects, and the setting would be one more key of `kukw.config.toml`.

### Free prose, as now

* Good, because criteria read as natural language, and nothing has to be rewritten.
* Bad, because conditions and responses stay implicit, which the trial found in every requirement it rewrote.
