---
status: accepted
date: 2026-12-28
---

# End with kukw: end the ranges that the next link at its indentation would end

## Context and Problem Statement

0077, "Fingerprint the code of a trace link from its comment to the next one at the same or a lesser indentation", lets a `kukw: end` comment trim the range of a link.
Ranges can be nested, such as that of a linked field inside that of a linked structure, or that of a method inside that of a class, so several ranges can be open where a `kukw: end` stands.
This was asked in [#116](https://github.com/Double-oxygeN/kukw/issues/116).
Which of the open ranges does a `kukw: end` end?

## Decision Drivers

* After a linked field, the range of the field can be ended without ending that of the structure around it.
* After the last method of a class, one comment can end the ranges of the method and of the class.
* There is one rule for what ends a range, so that a reader sees from the indentation what a comment ends.

## Considered Options

* Every open range whose comment has the same or a deeper indentation, as the next link does
* The innermost open range
* Every open range

## Decision Outcome

Chosen option: "Every open range whose comment has the same or a deeper indentation, as the next link does", because every `kukw:` comment then ends ranges by one rule, and the indentation of a `kukw: end` says which ranges it ends.

- A `kukw: end` that ends no range is an error, such as one with a deeper indentation than every open range.
- The rule is stated by `TRACE_008`, and described in [docs/trace-links.md](../trace-links.md#what-a-comment-covers).

### Consequences

* Good, because a `kukw: end` can be replaced by a link at the same place, or a link by a `kukw: end`, without a change to the ranges before it.
* Bad, because a `kukw: end` with a wrong indentation can end more ranges than meant, and nothing reports it. `kukw show-requirements` shows the ranges.

## Pros and Cons of the Options

### Every open range whose comment has the same or a deeper indentation, as the next link does

* Good, because it covers both a field in a structure and the end of a class.
* Bad, because the indentation of the comment matters.

### The innermost open range

* Good, because the indentation of the comment does not matter.
* Bad, because the end of a class needs one `kukw: end` for the method and one for the class, and a reader has to count the open ranges.

### Every open range

* Good, because it is the simplest rule.
* Bad, because the range of a field cannot be ended without ending that of the structure around it.
