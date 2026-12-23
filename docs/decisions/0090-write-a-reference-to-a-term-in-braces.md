---
status: accepted
date: 2026-12-23
---

# Write a reference to a term in braces

## Context and Problem Statement

A criterion refers to a term in the text of its slots (0082, "Define the terms of requirements in a glossary of Lean declarations"), with the reference name of the term (0084, "Give a term a reference name and a display name").
The text may be written in any language, and may hold any character.
How is a reference written?
This was asked in [#123](https://github.com/Double-oxygeN/kukw/issues/123).

## Decision Drivers

* A reference is told apart from the text around it, in any language.
* An error is shown at the reference that causes it.
* Few texts have to be changed because they already use the characters of a reference.

## Considered Options

* `{name}`, as in the interpolated strings of Lean
* `[[name]]`

## Decision Outcome

Chosen option: "`{name}`, as in the interpolated strings of Lean", because Lean already parses it and knows the place of each reference.
In a trial, references were resolved in English and in Japanese text, and a misspelled one was an error at its place.
The form is stated by `REQ_007`.

### Consequences

* Good, because it is a form that users of Lean know.
* Good, because an editor goes from a reference to its term.
* Bad, because the character `{` is written `\{` in a slot and in a definition.

## Pros and Cons of the Options

### `{name}`, as in the interpolated strings of Lean

* Good, because the parser of Lean is used as it is.
* Bad, because braces are common in the texts of some projects, such as in examples of code.

### `[[name]]`

* Good, because it is rare in other text, so that almost nothing has to be escaped.
* Bad, because Kukw has to parse it and to compute the place of each reference itself.
