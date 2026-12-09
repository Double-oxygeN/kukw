---
status: accepted
date: 2026-12-09
---

# Word the v1.0 goal for every target project

## Context and Problem Statement

The [v1.0 goal](../../ROADMAP.md#v1-goal) says that goals 1 to 3 together mean that Kukw has reached bootstrapping level B3.
A bootstrapping level is reached when Kukw provides what the level describes for every target project, and Kukw's own development uses it ([docs/vision.md](../vision.md#bootstrapping)).
Goals 2 and 3 were worded for this repository only:

* Goal 2: "The clarification of Kukw's own requirements is supported by agents driven by Kukw."
* Goal 3: "CI verifies, for every requirement in this repository, that its status is consistent, that every trace link resolves, and that it has reached the formal level decided during clarification before it counts as implemented."

Met as written, they could be met with agents and checks that work for this repository only, and would not mean B3.
How are goals 2 and 3 worded, so that they match the level they claim?

## Decision Drivers

* The goals mean the bootstrapping level that the v1.0 goal claims, under the criterion for levels in [docs/vision.md](../vision.md#bootstrapping).
* A product question is not solved for this repository only.
* The goals stay checkable on Kukw's own development.

## Considered Options

* Word goals 2 and 3 for every target project, and keep Kukw's own use in them
* Keep goals 2 and 3, and drop the claim that goals 1 to 3 mean B3
* Keep the goal as it is

## Decision Outcome

Chosen option: "Word goals 2 and 3 for every target project, and keep Kukw's own use in them", because it is the only option under which the goals mean B3 by the criterion for levels.

Goals 2 and 3 become:

* Goal 2: "Kukw provides agents that support the clarification of the requirements of a target project, and the clarification of Kukw's own requirements uses them."
* Goal 3: "Kukw checks, for every requirement of a target project, that its status is consistent, that every trace link resolves, and that it has reached the formal level decided during clarification before it counts as implemented, and the CI of this repository runs the check on Kukw's own requirements."

Goal 1 stays as it is: a feature that goes through the full cycle "using Kukw itself" already needs Kukw to provide the cycle, and Kukw's own development to use it.
Goals 4 to 6 are already worded for every target project.

### Consequences

* Good, because goals 1 to 3 mean B3 by the criterion for levels.
* Good, because work for goals 2 and 3 is planned as product work, with its use in this repository as the work that follows.
* Bad, because goal 3 needs Kukw to know the status of every requirement of a target project, which Kukw does not track yet.

### Confirmation

When a milestone is planned or reviewed against the v1.0 goal, review checks that the work for goals 2 and 3 provides its feature for every target project and that Kukw's own development uses it.

## Pros and Cons of the Options

### Word goals 2 and 3 for every target project, and keep Kukw's own use in them

* Good, because the goals and the level they claim follow the same criterion.
* Neutral, because the goals become longer.

### Keep goals 2 and 3, and drop the claim that goals 1 to 3 mean B3

* Good, because nothing in the goals changes.
* Bad, because v1.0 would no longer target a bootstrapping level, although the vision states the level targeted for v1.0 in the v1.0 goal.

### Keep the goal as it is

* Good, because nothing changes.
* Bad, because the goal could be met without B3, while it says that it means B3.
