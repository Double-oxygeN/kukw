---
status: accepted
date: 2026-12-20
---

# Leave the actions that a model check never enables to review

## Context and Problem Statement

A criterion at `modelChecked` is formalized by a Veil model and checked by `#model_check` in every reachable state of a finite instance, as decided in 0066, "Decide the verification level of each acceptance criterion during clarification".
An action that the instance never enables adds no state, so a property that is about what the action does holds vacuously, and the model check passes.
With the pinned revision of Veil, `#model_check` reports in a build only that it found no violation and how many states it explored.
Veil counts the states that each action generates, and shows the actions that were never enabled only in the editor, in the infoview of the model check.
A command after the model check can read these counts only through a registry inside Veil, which is not part of its interface.
A `sat trace` query can show that an action can be taken: when no trace exists, it fails the build. It passes when the SMT solver finds such a trace in some instantiation within a bound of steps, which need not be the instance that `#model_check` checks.
This is a different question from the coverage of the acceptance criteria: `kukw check-links` already reports a criterion at `modelChecked` to which no property of a Veil model is linked, as `TRACE_003` states, but not whether the model check reaches the actions of the model.
This was asked in [#53](https://github.com/Double-oxygeN/kukw/issues/53).
Does Kukw report an action that a model check never enables?

## Decision Drivers

* A model check that passes only because an action is never enabled does not count as checking the criteria of that action.
* Kukw depends only on what Veil offers as its interface, so that an update of Veil does not break a check of Kukw silently.
* Kukw does not wait for a change in Veil.
* A spec does not have to add declarations only for Kukw.

## Considered Options

* Kukw reports nothing; review checks it
* A command of Kukw after the model check reads the counts of Veil, and fails when an action is never enabled
* Veil gets an option that fails a model check when an action is never enabled, and the library of specs sets it
* A spec has a `sat trace` query for each action that is linked to a criterion

## Decision Outcome

Chosen option: "Kukw reports nothing; review checks it", because the counts of a model check are not part of the interface of Veil, an option in Veil would make Kukw wait for Veil, and a `sat trace` query checks a bound of steps instead of the instance that the model check checks, while the author and the reviewer of a spec see the actions that were never enabled in the editor.
How a review checks it is described in [docs/formal-base.md](../formal-base.md#ears-and-veil).
This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit), to be reconsidered when Veil offers the action coverage of a model check in its interface.

### Consequences

* Good, because Kukw depends on nothing inside Veil, and a spec needs no declaration only for Kukw.
* Bad, because a model check that never enables an action still passes, in a build and in CI, and a criterion of that action counts as `modelChecked` unless a review finds it.
* Bad, because the review depends on the editor: a build and its log do not show the actions that were never enabled.

## Pros and Cons of the Options

### Kukw reports nothing; review checks it

* Good, because nothing changes in Kukw or in Veil.
* Bad, because nothing repeats the check after a change to the model.

### A command of Kukw after the model check reads the counts of Veil, and fails when an action is never enabled

* Good, because a build fails on the instance that the model check checks.
* Bad, because it reads a registry inside Veil, which can change with any revision of Veil.
* Bad, because it is not confirmed that the counts are complete when the command runs, if the default mode of `#model_check` hands a long search over to a compiled checker in the background.

### Veil gets an option that fails a model check when an action is never enabled, and the library of specs sets it

* Good, because Veil checks it where it counts the states, and Kukw depends only on an option.
* Bad, because Kukw waits for Veil to accept and release the option.

### A spec has a `sat trace` query for each action that is linked to a criterion

* Good, because it uses only the interface of Veil, and a build fails when no trace exists.
* Bad, because it passes when a trace exists in some instantiation within a bound of steps, not necessarily the instance of the model check, so an action can pass it and still never be enabled in the model check.
* Bad, because a spec writes a query for each action, and Kukw does not check that the queries are there until it can link trace queries, as [#110](https://github.com/Double-oxygeN/kukw/issues/110) asks.
