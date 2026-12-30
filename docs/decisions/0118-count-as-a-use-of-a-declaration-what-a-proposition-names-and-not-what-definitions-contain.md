---
status: accepted
date: 2026-12-29
---

# Count as a use of a declaration what a proposition names, and not what definitions contain

## Context and Problem Statement

0117, "Check that the propositions of a criterion use the declarations of its terms", has Kukw report a criterion whose propositions do not use the declaration of a term.
0102, "Count as a use of a type what a proposition names, and not what definitions contain", said what a use is when only types represented terms.
An action or a component of the state of a Veil model needs an answer too: Veil puts the transitions of all actions, and all components, into the definition of every property and formula.
What counts as a use?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A use says that the proposition speaks of the term.
* A reader of the proposition sees the use without opening definitions.
* Common ways to write a proposition, such as `c.level = .proved` or `⟨ ship i o ⟩`, are uses.

## Considered Options

* The proposition names the declaration, or one in whose own type it occurs, and writes an action or a component of the state
* The proposition names the declaration
* The declaration is reached through definitions too

## Decision Outcome

Chosen option: "The proposition names the declaration, or one in whose own type it occurs, and writes an action or a component of the state", because the proposition then shows what it speaks of, and a field or a constructor of a type counts without repeating its name.

- Actions and components are looked up among the names that the text of a property or a formula writes, because the definition that Veil makes of it does not tell which ones the text names.
- A field or a constructor that the text writes counts when the proposition names its type, also where Lean does not keep it, such as `day` in `{ day := d }`. So what `kukw show-requirements` shows as a word that represents a term is a use of it too.
- What the guards of an action need is a part of its type in Lean, and is not counted: the action contains it.
- 0102 compared the options for types, on 85 pairs of a criterion and a term that it refers to and 1258 other pairs. The chosen rule found a use in 34 and 33 of them, and the one through definitions in 34 and 58, so that it accepts more without finding more.

The rules are stated by `TRACE_007`, and described in [docs/formal-base.md](../formal-base.md#use-of-declarations).
This record supersedes 0102.

### Consequences

* Good, because the terms of a criterion are seen in the text of its proposition.
* Good, because a proposition about a large structure or function does not use every declaration in it.
* Bad, because a predicate that shortens a proposition hides the use of a declaration in its definition, so that the proposition is written out.
* Bad, because Kukw depends on how Veil defines a property and a formula, which may change with Veil.

## Pros and Cons of the Options

### The proposition names the declaration, or one in whose own type it occurs, and writes an action or a component of the state

* Good, because it accepts a field, a constructor and a function over a type.
* Bad, because a function over a type counts also when the proposition says nothing of its argument.

### The proposition names the declaration

* Good, because it is the simplest rule.
* Bad, because `c.level = .proved` may be no use of the type of levels, depending on how it is written.

### The declaration is reached through definitions too

* Good, because propositions may be short.
* Bad, because the relation is seen only by opening definitions, and a proposition about a large function uses all its types.
