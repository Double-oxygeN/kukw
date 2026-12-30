---
status: accepted
date: 2026-12-30
---

# Let code follow the definitions and the types that the propositions of any criterion use

## Context and Problem Statement

0107, "Let the implementation name only the declarations that it follows", has code name after `follows` the declarations of the specs that it corresponds to.
0111, "Let code follow the definitions that the propositions of any criterion use", accepted definitions and actions, and a type only where a spec links it to a term.
A proposition has to give a form to what a criterion can leave to its words, so it has types for what holds several things together, such as a comment with its place, and for the cases of a result.
Code can correspond to these, and to a component of the state of a Veil model, before the word is a term.
Which declarations does Kukw accept after `follows`?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* The counterpart of code can be named, also when it is a type, a helper in the specs, or what a model records.
* A declaration that no claim depends on is found by a machine, because following it connects the code to no proof.
* The words of the propositions become terms step by step, and code need not wait for it.

## Considered Options

* The definitions and the types that a proposition of any criterion uses, directly or through others, and the actions and the components of the Veil model of a linked property
* The definitions and the actions, and a type or a component only where it represents a term
* Every declaration of the formal base but a claim

## Decision Outcome

Chosen option: "The definitions and the types that a proposition of any criterion uses, directly or through others, and the actions and the components of the Veil model of a linked property", because a claim depends on each of them, and each can have a counterpart in the code.

- The initializer of a Veil model counts as an action here.
- A declaration of a Veil model that a spec links to a criterion beside its properties, such as a ghost relation, is accepted too.
- What states a claim, such as a theorem, a property, an assumption or a trusted invariant, is not accepted, and neither is a field or a constructor of a type, unless it represents a term.
- What Veil makes for a model and no spec writes is not accepted, such as the structure of its state or the class of an `enum`.
- A type that no code follows is no error. The code may use a type of a library, or have no type of its own.
- That code follows a type or a component does not show that a criterion is implemented (0120, "Show that a criterion is implemented by the predicates, functions and actions that its propositions write").
- This is wider than what 0118, "Count as a use of a declaration what a proposition names, and not what definitions contain", counts. There, a use has to be seen in the proposition itself. Here, the question is whether a claim depends on the declaration.

The rules are stated by `TRACE_005`, and described in [docs/trace-links.md](../trace-links.md#code-and-definitions).
This record supersedes 0111.

### Consequences

* Good, because comparing types side by side shows differences that no link showed. In a trial, 11 of 20 types of this kind had a counterpart, and two pairs differed.
* Good, because code can follow a helper, such as the part of a check that reports one kind of error, without a proposition of its own.
* Good, because a definition that only helps a proof, or that no criterion rests on, is reported.
* Bad, because a declaration of another part of the specs is accepted, although it has nothing to do with the code. Review finds it.
* Bad, because Kukw depends on how Veil names the transition of an action and the fields of the state.

## Pros and Cons of the Options

### The definitions and the types that a proposition of any criterion uses, directly or through others, and the actions and the components of the Veil model of a linked property

* Good, because it accepts every counterpart that was looked at.
* Bad, because a large definition brings in all that it uses.

### The definitions and the actions, and a type or a component only where it represents a term

* Good, because a type in the code always has a word of the requirements.
* Bad, because a type becomes a term only so that code can name it.

### Every declaration of the formal base but a claim

* Good, because it is the simplest rule.
* Bad, because a wrong name is found only when it does not exist.
