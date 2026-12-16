---
status: accepted
date: 2026-12-16
---

# Read `kukw.config.toml` only at the root of the project

## Context and Problem Statement

The `kukw` commands are run at the root of a project, where they read `kukw.config.toml`.
They could also look for the file in the directories above the working directory, or take another file as an option.
Where does a `kukw` command look for `kukw.config.toml`?

## Decision Drivers

* A command reads the settings of its own project.
* Every command reads the settings the same way.

## Considered Options

* Only in the working directory, at the root of the project
* In the working directory and the directories above it

## Decision Outcome

Chosen option: "Only in the working directory, at the root of the project", because the commands are run at the root of the project, as `kukw next-id` is, and a file in a directory above could belong to another project.
Which file a command reads is stated by `PROJ_001`.

### Consequences

* Good, because a command never reads the settings of another project.
* Bad, because a command run below the root does not find the settings.

## Pros and Cons of the Options

### Only in the working directory, at the root of the project

* Good, because a file in a directory above, which could belong to another project, is never read.
* Bad, because the commands are run at the root of the project only.

### In the working directory and the directories above it

* Good, because the commands could be run anywhere in a project.
* Bad, because a file in a directory above could belong to another project.
