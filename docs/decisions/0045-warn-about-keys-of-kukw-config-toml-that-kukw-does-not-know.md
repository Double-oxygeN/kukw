---
status: accepted
date: 2026-12-16
---

# Warn about keys of `kukw.config.toml` that Kukw does not know

## Context and Problem Statement

`kukw.config.toml` holds the settings of a project, and later versions of Kukw add settings to it.
A misspelled key would set nothing.
What does Kukw do with a key that it does not know?

## Decision Drivers

* A file written for a later version of Kukw can still be read.
* A misspelled key is noticed.

## Considered Options

* Accept it, and print a warning that names it
* Reject it as an error
* Ignore it silently

## Decision Outcome

Chosen option: "Accept it, and print a warning that names it", because a file with settings of a later version still works, and a misspelled key is still reported.
The warning is stated by `PROJ_001`.

### Consequences

* Good, because a project can use one file with several versions of Kukw.
* Bad, because a misspelled `formalDir` falls back to `formal/` with only a warning; the command then usually fails, because the project has no formal base there.

## Pros and Cons of the Options

### Accept it, and print a warning that names it

* Good, because a file with settings of a later version still works, and a misspelled key is still reported.
* Bad, because a misspelled key is only a warning, and the default is used for it.

### Reject it as an error

* Good, because a misspelled key is never missed.
* Bad, because a file written for a later version of Kukw would then fail.

### Ignore it silently

* Good, because a file of any version works.
* Bad, because a misspelled key would go unnoticed.
