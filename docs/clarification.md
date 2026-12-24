# Clarifying a requirement of a target project

Clarification is the step of the [Kukw cycle](vision.md#the-kukw-cycle) that turns a requirement in natural language into a clarified requirement, by asking questions.
This document describes, for every target project, Kukw included, the cases outside the normal use of the system that clarification goes through.
What clarification produces is listed in [the cycle](vision.md#the-kukw-cycle), and how a clarified requirement is written is described in [docs/formal-base.md](formal-base.md#requirements).

<a id="cases-outside-normal-use"></a>

## Cases outside normal use

The normal use of a feature is stated first, and what happens outside it is easily left out, such as an error of the user or an environment that is not set up.
The checks of Kukw follow the acceptance criteria, so none of them finds behavior that no criterion states.
Clarification therefore goes through the lists below for the behavior that the requirement states, and asks what the system does in each case that can occur.

The lists name kinds of cases, not every case: they are a start for questions, and a project may add kinds of its own.

<a id="cases-of-every-system"></a>

### For every system

What a user writes or enters:

- A required part is missing.
- A part has a wrong form, is repeated, or is not expected there.
- It is right in itself, but it is in the wrong place.

What the system reads or depends on, such as files, settings, the output of another tool, or another system:

- It does not exist yet, as in a project that has just started.
- The step that prepares it, such as a build, was not run, was run before the last change, or was run with another version of a tool.
- It exists, but the system cannot read or reach it, such as for lack of permission. This is not the same case as one that does not exist.

Several errors at once:

- More than one error applies: which of them the system reports.
- One mistake leads to further errors: whether the system reports only the mistake.

What a message or a report says:

- What is wrong, in terms of what the user wrote or did, and what to do about it.
- The order of its entries, and its wording when there is no entry and when there is one.

<a id="cases-of-commands"></a>

### For commands

These are asked in addition for a system, or a part of one, that is run from a command line:

- An argument is missing, is not expected, or is not known.
- For each error and each warning: what is printed on standard output and on standard error, and the exit status.

<a id="outcome-of-a-case"></a>

### The outcome of each case

Each case that can occur gets one of these outcomes, which the owner of the requirement decides:

- **Stated.** A criterion of the requirement states what the system does, often with the keyword `if` (see [Acceptance criteria](formal-base.md#acceptance-criteria)).
- **Stated elsewhere.** A criterion of another requirement already states it, such as for behavior that several commands share. It is not repeated.
- **Left out on purpose.** No criterion states it. The case is recorded with a short reason where the project tracks the status of its requirements, not in the requirement itself.

The record of the cases that are left out lets validation and later readers tell them from cases that nobody thought of.
A case that cannot occur, or that a criterion states, needs no record.
When a requirement is clarified again, the lists are gone through again for the behavior that changes.
