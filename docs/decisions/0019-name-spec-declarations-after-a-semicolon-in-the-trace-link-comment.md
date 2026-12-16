---
status: accepted
date: 2026-12-16
---

# Name spec declarations after a semicolon in the trace link comment

## Context and Problem Statement

The implementation links the requirement it serves, and a test the criteria it checks, with `kukw:` comments, and a spec links criteria with `formalizes`.
So the implementation, the tests and the spec are only siblings under a requirement or a criterion: nothing says that a function of the implementation follows a function of the spec, or that a test checks the claim of a theorem of the spec with representative values.
How do the implementation and the tests name the spec declarations they relate to?

## Decision Drivers

* The links of the implementation and the tests keep naming the requirements and the criteria they serve, so that the status of a requirement does not depend on a spec.
* The form carries over to code in any language that has line comments.
* A name is checked by machine where it can be: spec declarations are Lean declarations of the formal base.

## Considered Options

* After a semicolon in the same comment
* A comment of its own for the spec declarations
* Spec declarations instead of requirements

## Decision Outcome

Chosen option: "After a semicolon in the same comment", because the requirement and the spec declarations of one artifact then stand together, the links to requirements stay as they are, and one comment is read the same way in every language.
The form is stated by `TRACE_004`, what a comment names is described in [docs/trace-links.md](../trace-links.md#what-a-comment-names), and the check of the names by `TRACE_005`.

### Consequences

* Good, because it is written where each part of the implementation and each test stands which part of the spec it follows or checks.
* Good, because a comment without a semicolon keeps its meaning.
* Bad, because a comment gets longer, and a test that checks several theorems names all of them.
* Bad, because the names are not checked when the code is built, and a renamed spec declaration is found only when Kukw checks the comments.

## Pros and Cons of the Options

### After a semicolon in the same comment

* Good, because one comment says what an artifact serves and which part of the spec it relates to.
* Bad, because a comment gets longer.

### A comment of its own for the spec declarations

* Good, because each line stays short.
* Bad, because a line of spec declarations can stand without a requirement, or above another artifact than its requirement after the code is moved, and the reader has to pair the lines.

### Spec declarations instead of requirements

* Good, because the requirement could be found from the links of the spec.
* Bad, because an artifact that follows a declaration that no `formalizes` links would serve no requirement, and an artifact of a requirement without a spec would need another form.

## More Information

This choice is listed in the decisions to revisit in [ROADMAP.md](../../ROADMAP.md#revisit).
