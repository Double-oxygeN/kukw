---
status: accepted
date: 2026-12-16
---

# Reject a file that entries with different line comments select

## Context and Problem Statement

Each entry of the setting `code` names files with patterns and gives them one line comment.
Two entries can select the same file.
What happens when entries with different line comments select the same file?

## Decision Drivers

* A file has one language, so it has one line comment.
* A mistake in the setting is found.

## Considered Options

* It is an error
* The file is read once with each line comment

## Decision Outcome

Chosen option: "It is an error", because a file has one language, so two line comments are a mistake in the setting.
The error is stated by `PROJ_002`.

### Consequences

* Good, because every file is read with exactly one line comment.
* Neutral, because entries with the same line comment may overlap.

## Pros and Cons of the Options

### It is an error

* Good, because a mistake in the setting is found.
* Bad, because entries that overlap have to be written with care.

### The file is read once with each line comment

* Good, because no setting is an error.
* Bad, because a file has one language, so two line comments are a mistake in the setting, which would go unnoticed.
