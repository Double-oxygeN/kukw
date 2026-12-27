---
status: accepted
date: 2026-12-27
---

# Count as a use of a type what a proposition names, and not what definitions contain

## Context and Problem Statement

0101, "Check that the propositions of a criterion use the types of its terms", has Kukw report a criterion whose propositions do not use the type of a term.
A proposition can name the type, name something whose type mentions it, such as a field, or reach it only through definitions and structures.
A structure such as one for a whole project reaches nearly every type, and so does a large function.
What counts as a use?
This was asked in [#151](https://github.com/Double-oxygeN/kukw/issues/151).

## Decision Drivers

* A use says that the proposition speaks of the term.
* A reader of the proposition sees the use without opening definitions.
* Common ways to write a proposition, such as `c.level = .proved`, are uses.

## Considered Options

* The proposition names the type, or a declaration in whose own type it occurs
* The proposition names the type
* The type is reached through definitions too
* The type is reached through definitions and the fields of structures too

## Decision Outcome

Chosen option: "The proposition names the type, or a declaration in whose own type it occurs", because the proposition then shows what it speaks of, and a field or a constructor of the type counts without repeating its name.

The options were compared on 85 pairs of a criterion and a term that it refers to, and, as a measure of what a use says, on the 1258 pairs of a criterion and a term that it does not refer to:

| Option | Pairs with a use | Other pairs with a use |
| --- | --- | --- |
| Names the type | 29 | 32 |
| Or a declaration in whose type it occurs | 34 | 33 |
| Through definitions too | 34 | 58 |
| Through fields of structures too | 35 | 60 |

Of a property or a formula of a Veil model, what it names counts, and not what Veil adds to its definition: the transitions of all actions and what their guards need.
The rules are stated by `TRACE_007`, and described in [docs/formal-base.md](../formal-base.md#use-of-types).

### Consequences

* Good, because the terms of a criterion are seen in the text of its proposition.
* Good, because a proposition about a large structure or function does not use every type in it.
* Bad, because a predicate that shortens a proposition hides the use of a type in its definition, so that the proposition is written out.
* Bad, because Kukw depends on how Veil defines a property and a formula, which may change with Veil.

## Pros and Cons of the Options

### The proposition names the type, or a declaration in whose own type it occurs

* Good, because it accepts a field, a constructor and a function over the type.
* Bad, because a function over the type counts also when the proposition says nothing of its argument.

### The proposition names the type

* Good, because it is the simplest rule.
* Bad, because `c.level = .proved` may be no use of the type of levels, depending on how it is written.

### The type is reached through definitions too

* Good, because propositions may be short.
* Bad, because the relation is seen only by opening definitions, and a proposition about a large function uses all its types.

### The type is reached through definitions and the fields of structures too

* Good, because nothing that depends on the type is reported.
* Bad, because a proposition about a criterion then uses the type of levels also when it says nothing of the level.
