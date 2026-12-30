---
status: accepted
date: 2026-12-30
---

# Take as the words of a proposition what it names and its text writes

## Context and Problem Statement

A proof speaks only of the declarations of the specs, and what it proves holds of the code as far as each declaration that the proposition names has a counterpart there.
To show for a proposition which of its declarations represent a term and which ones code follows, Kukw has to know which declarations these are.
Lean adds declarations that no one wrote to a proposition, such as the constraint of a type or a coercion, and Veil puts all components and all transitions of a model into the definition of each property.
What are the words of a proposition?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A reader finds each word in the text of the proposition.
* What a proposition speaks of is not left out, however it is written.
* A word is something that can represent a term, or that code can follow.

## Considered Options

* What the proposition names as Lean elaborates it, and its text writes too
* What the proposition names as Lean elaborates it
* The identifiers of the text

## Decision Outcome

Chosen option: "What the proposition names as Lean elaborates it, and its text writes too", because the text shows what was meant, and Lean tells which declaration each part of it stands for.

- For a theorem, Lean records for each identifier, field, constructor and notation of the text what it stands for. A declaration that is only behind a symbol of Lean, such as an instance for `<`, is not among the words, unless the proposition writes its name.
- For a property or a formula of a Veil model, the text is compared by name with what the claim names, because Veil elaborates it together with what it adds. A variable that the text binds is told apart, such as one of `∀`, `∃`, a function, a `let` or a pattern of `match`.
- What states a claim, such as a theorem that a proposition applies, is no word, because it can neither represent a term nor be followed by code. Neither is what only Veil names, such as a value of an `enum`, which Veil makes a field of a class.
- A field and a constructor count as their type, because code can follow neither on its own, unless they represent a term. Then they are words themselves, so that a reader finds the term. For both, the proposition has to name only the type, because Lean keeps neither the field of `{ status := s }` nor the constructor of a pattern of `match` in the proposition itself.
- This is narrower than what 0118, "Count as a use of a declaration what a proposition names, and not what definitions contain", counts as a use, where the type of what a proposition names counts too.

The rules are stated by `TRACE_007`, and described in [docs/formal-base.md](../formal-base.md#words).

### Consequences

* Good, because each word is seen in the proposition, in the order in which it is written.
* Good, because a word is found also when it is written with a dot, in angle brackets or with a notation.
* Bad, because Kukw depends on what Lean records for the text, which may change with Lean.
* Bad, because a proposition that hides something in a definition does not show it as a word.

## Pros and Cons of the Options

### What the proposition names as Lean elaborates it, and its text writes too

* Good, because neither what Lean adds nor a variable of a theorem is among the words.
* Bad, because the specs have to be built again when what counts as written changes.

### What the proposition names as Lean elaborates it

* Good, because it can be read from what is recorded already.
* Bad, because a reader does not find some of the words in the text, such as the constraint of a type.

### The identifiers of the text

* Good, because it needs nothing of Lean.
* Bad, because a name alone does not tell a declaration from a variable, and a notation writes no identifier.
