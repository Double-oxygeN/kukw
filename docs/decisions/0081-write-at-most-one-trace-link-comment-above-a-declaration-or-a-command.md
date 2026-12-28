---
status: accepted
date: 2026-12-21
---

# Write at most one trace link comment above a declaration or a command

## Context and Problem Statement

[docs/trace-links.md](../trace-links.md#placement) let several `kukw:` comments stand above the same declaration or command.
0077, "Fingerprint the code of a trace link from its comment to the next one at the same or a lesser indentation", ends the range of a link before the next `kukw:` comment at the same or a lesser indentation. So every comment of a stack except the last covers only its own line, and a change to the code below it would not make the judgment of its criteria stop counting.
Comments are stacked to pair groups of the criteria that a test checks with the spec declarations whose claims it checks for them, because a comment has one list after `tests` and one after `checks`. `kukw check-links` checks each criterion and each declaration of a comment on its own, and `kukw show-requirements` shows under each criterion the names after `checks` of each `tests` comment that names it.
This was found in the review of the pull request for [#115](https://github.com/Double-oxygeN/kukw/issues/115).
How do several links to the same declaration or command get the code below them into their range?

## Decision Drivers

* The range of every link covers the code that the link stands for.
* The rule of the range stays as 0077 states it.
* A comment says which spec declarations a test checks for which criteria.

## Considered Options

* At most one `kukw:` comment stands above a declaration or a command; a test that would need several is split into tests that each need one
* At most one `kukw:` comment stands above a declaration or a command; a stack is merged into one comment
* Consecutive `kukw:` comments at the same indentation form one group, and each comment of the group has the range of the group, from its first line

## Decision Outcome

Chosen option: "At most one `kukw:` comment stands above a declaration or a command; a test that would need several is split into tests that each need one", because the range of 0077 then needs no exception, and a test that checks groups of criteria with different spec declarations checks more than one thing, so each part becomes a test with its own pairing.

- The rule is stated in [docs/trace-links.md](../trace-links.md#placement). Kukw reports a link that covers no code, as `TRACE_008` states, and so a stack.

### Consequences

* Good, because the range of each link covers the code below it.
* Good, because each comment pairs the criteria of a test with the spec declarations that it checks for them.
* Bad, because a test that checks many things at once, such as one that checks that every problem is reported in one run, is split, and the part that checks them together names only the criteria that it checks together.
* Bad, because only a review finds a stack with a doc comment between its comments, which Kukw does not tell from code.

## Pros and Cons of the Options

### At most one `kukw:` comment stands above a declaration or a command; a test that would need several is split into tests that each need one

* Good, because the range needs no exception and the pairing stays.
* Bad, because tests are split, and a project that stacks comments changes its tests.

### At most one `kukw:` comment stands above a declaration or a command; a stack is merged into one comment

* Good, because the tests stay as they are.
* Bad, because the pairing of criteria with spec declarations is lost: `kukw show-requirements` shows under each criterion the declarations that the test checks for the other criteria too.
* Bad, because the comment becomes long.

### Consecutive `kukw:` comments at the same indentation form one group, and each comment of the group has the range of the group, from its first line

* Good, because the comments and the tests stay as they are.
* Bad, because the range of 0077 needs an exception for groups.
