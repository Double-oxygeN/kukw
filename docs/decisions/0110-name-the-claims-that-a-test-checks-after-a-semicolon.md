---
status: accepted
date: 2026-12-29
---

# Name the claims that a test checks after a semicolon

## Context and Problem Statement

A test names the acceptance criteria that it checks with a `kukw:` comment, and a spec links criteria with `formalizes`.
So a test and a spec are only siblings under a criterion: nothing says that the test checks the claim of a theorem or a property of the spec with representative values.
0019, "Name spec declarations after a semicolon in the trace link comment", decided how the implementation and the tests name the declarations of the specs that they relate to, and kept the requirements and the criteria in the comments of both.
0107, "Let the implementation name only the declarations that it follows", leaves the implementation without them, so what 0019 decided is left for the tests.
How does a test name the claims that it checks?
This was asked in [#159](https://github.com/Double-oxygeN/kukw/issues/159).

## Decision Drivers

* A criterion at `tested` has no spec, so a test names the criterion itself.
* The form carries over to code in any language that has line comments.
* A name is checked by machine where it can be: spec declarations are Lean declarations of the formal base.

## Considered Options

* After a semicolon in the same comment
* A comment of its own for the spec declarations
* Spec declarations instead of criteria

## Decision Outcome

Chosen option: "After a semicolon in the same comment", because the criteria and the claims that one test checks then stand together, and one comment is read the same way in every language.
The form is stated by `TRACE_004`, what a comment names is described in [docs/trace-links.md](../trace-links.md#what-a-comment-names), and the check of the names by `TRACE_005`.
This record supersedes 0019.

### Consequences

* Good, because each test says which claims of the specs it checks.
* Bad, because a comment gets longer, and a test that checks several theorems names all of them.
* Bad, because the names are not checked when the code is built, and a renamed spec declaration is found only when Kukw checks the comments.

## Pros and Cons of the Options

### After a semicolon in the same comment

* Good, because one comment says what a test serves and which part of the spec it relates to.
* Bad, because a comment gets longer.

### A comment of its own for the spec declarations

* Good, because each line stays short.
* Bad, because a line of spec declarations can stand without a criterion, or above another test than its criterion after the code is moved, and the reader has to pair the lines.

### Spec declarations instead of criteria

* Good, because tests and the implementation would have the same form.
* Bad, because a test of a criterion without a spec would need another form.

## More Information

This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit).
