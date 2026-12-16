---
status: accepted
date: 2026-12-16
---

# Write what clarification learns into the requirement, not its questions

## Context and Problem Statement

A requirement is made precise by asking questions during clarification ([principle 6](../vision.md#questions-over-guesses)).
The questions and their answers, or the decisions made while answering them, could be kept with the requirement.
What is kept of the clarification of a requirement?

## Decision Drivers

* A requirement explains itself and stays short.
* Too much recorded information makes implementations worse.

## Considered Options

* What was learned is written into the statement and the criteria; the questions are not recorded
* The questions and their answers are recorded with the requirement
* A short list of the decisions made during clarification is kept with the requirement

## Decision Outcome

Chosen option: "What was learned is written into the statement and the criteria; the questions are not recorded", because questions are a means to make a requirement precise, not part of it, and too much recorded information makes implementations worse.
Writing a requirement is described in [docs/formal-base.md](../formal-base.md#requirements).

### Consequences

* Good, because a requirement is read on its own.
* Bad, because what was learned during clarification is lost unless it is written into the statement and the criteria.

## Pros and Cons of the Options

### What was learned is written into the statement and the criteria; the questions are not recorded

* Good, because the requirement explains itself, and stays short.
* Bad, because the reasons for a criterion are not kept with it.

### The questions and their answers are recorded with the requirement

* Good, because the reasons for each criterion are kept.
* Bad, because the requirement no longer explains itself, and the record grows with every question.

### A short list of the decisions made during clarification is kept with the requirement

* Good, because the decisions are kept without every question.
* Bad, because the list repeats what the statement and the criteria should say, and the two can drift apart.
