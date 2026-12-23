---
status: accepted
date: 2026-12-23
---

# Judge a term on its own, and judge the criteria that refer to it again when its definition changes

## Context and Problem Statement

0076, "Judge the artifacts of each criterion together, with a fingerprint of each", has a person judge each criterion, and a judgment stops counting when the content of the requirement or of a linked artifact changes.
0086, "Link specs and the implementation to criteria and terms, never to a requirement alone", links spec definitions and code to a term.
Whether these carry the meaning of the term is judged by a person as well.
What is judged for a term, and what has to be judged again when a term or its artifacts change?
This was asked in [#99](https://github.com/Double-oxygeN/kukw/issues/99).

## Decision Drivers

* The review is local: a change to what carries a term is judged at the term, not at every criterion that refers to it.
* A criterion does not keep a judgment that was made with another meaning of its words.

## Considered Options

* A judgment of the term, and the criteria that refer to it judged again in full when its definition changes
* A judgment of the term, and only the question whether the criterion still holds asked again when its definition changes
* A judgment of the term, and the criteria that refer to it not affected
* No judgment of the term: its definition and its artifacts belong to each criterion that refers to it

## Decision Outcome

Chosen option: "A judgment of the term, and the criteria that refer to it judged again in full when its definition changes", because a changed definition changes what the criterion states, as a change to its own text does, while a change to the artifacts of the term is judged once.

- The judgment of a term keeps a fingerprint of its definition and of each artifact linked to it. It stops counting when one of them changes, and when an artifact is linked to the term or unlinked from it.
- The definitions of the terms that a criterion refers to are part of the content that its judgment covers. It stops counting when one of them changes, but not when only an artifact linked to the term changes. Code that names a term is an artifact of the term, not of the criteria that refer to it. As 0076 has it, code that follows a declaration linked to a criterion is an artifact of that criterion. Code that follows the definition of a term is not, unless the definition is linked to a criterion too.

The rules are stated by the requirement of the command that records the judgments, [#117](https://github.com/Double-oxygeN/kukw/issues/117), and by the requirement of [#123](https://github.com/Double-oxygeN/kukw/issues/123).

### Consequences

* Good, because a change to a spec definition or to code that carries a term is judged once, however many criteria refer to the term.
* Good, because no criterion keeps a judgment made with an older definition.
* Good, because a definition that a theorem uses outside its own declaration, which the fingerprint of the theorem does not cover (0078, "Fingerprint a spec declaration by its source text, recorded when the formal base is built"), is covered by the judgment of the term that it is linked to.
* Bad, because the fingerprint of a declaration of a Veil model covers the whole model (0078), so any change to the model asks for each term linked to it to be judged again.
* Bad, because a change to the definition of a term that many criteria refer to, also one that only rewords it, asks for all of them to be judged again.

## Pros and Cons of the Options

### A judgment of the term, and the criteria that refer to it judged again in full when its definition changes

* Good, because a definition is treated like the text of the criterion, with one rule for both.
* Bad, because the artifacts of the criterion are judged again although they did not change.

### A judgment of the term, and only the question whether the criterion still holds asked again when its definition changes

* Good, because less is judged again.
* Bad, because the tests and the specs of the criterion were judged against the old meaning too.

### A judgment of the term, and the criteria that refer to it not affected

* Good, because every change is judged in one place.
* Bad, because nothing shows that the meaning of the criteria changed.

### No judgment of the term: its definition and its artifacts belong to each criterion that refers to it

* Good, because there is one kind of judgment.
* Bad, because a change to code that carries a term is judged again at every criterion that refers to the term.
