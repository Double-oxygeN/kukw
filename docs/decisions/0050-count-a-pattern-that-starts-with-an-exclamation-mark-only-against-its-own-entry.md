---
status: accepted
date: 2026-12-16
---

# Count a pattern that starts with `!` only against its own entry

## Context and Problem Statement

A pattern with `!` excludes files from its own entry, and a pattern that excludes nothing may be mistyped.
When does a pattern with `!` count as excluding nothing?

## Decision Drivers

* A mistyped exclusion is noticed.
* Kukw searches only the directories that the patterns may match.

## Considered Options

* When it excludes no file that a pattern of its own entry without `!` matches
* When it matches no file of the project

## Decision Outcome

Chosen option: "When it excludes no file that a pattern of its own entry without `!` matches", because a mistyped exclusion is then reported even when it matches some other file of the project, and Kukw searches only the directories that the patterns without `!` may match.
The warning is stated by `PROJ_002`.

### Consequences

* Good, because a mistyped exclusion is found.
* Bad, because an exclusion copied into several entries is reported for each entry from which it excludes nothing.

## Pros and Cons of the Options

### When it excludes no file that a pattern of its own entry without `!` matches

* Good, because a mistyped exclusion is reported even when the project has another file that it matches.
* Good, because Kukw searches only the directories that the patterns without `!` may match.
* Bad, because a copy of an exclusion in several entries is reported for each entry from which it excludes nothing.

### When it matches no file of the project

* Good, because an exclusion that matches anything is never reported.
* Bad, because a mistyped exclusion, such as `!vendor/**` written for `!src/vendor/**`, would go unnoticed whenever the project has a `vendor/` at its root.
