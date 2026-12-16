---
status: accepted
date: 2026-12-16
---

# Warn about a pattern that matches no file

## Context and Problem Statement

A pattern of the setting `code` may match no file, because it is misspelled, or because the project does not have the files yet.
What happens when a pattern matches no file?

## Decision Drivers

* A misspelled pattern is noticed.
* A project can name files that it does not have yet.

## Considered Options

* A warning that names the pattern; the exit status does not change
* An error

## Decision Outcome

Chosen option: "A warning that names the pattern; the exit status does not change", because a project may name files that it does not have yet, such as the tests of a new directory.
The warning is stated by `PROJ_002`.

### Consequences

* Good, because a misspelled pattern is reported.
* Bad, because a project that names files it does not have yet sees the warning until it has them.

## Pros and Cons of the Options

### A warning that names the pattern; the exit status does not change

* Good, because a misspelled pattern is reported, and a project can name files that it does not have yet.
* Bad, because a warning can be overlooked.

### An error

* Good, because a misspelled pattern is never missed.
* Bad, because a project may name files that it does not have yet, such as the tests of a new directory.
