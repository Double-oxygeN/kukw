---
status: proposed
date: 2026-12-21
---

# Fingerprint the code of a trace link from its comment to the next one at the same or a lesser indentation

## Context and Problem Statement

0076, "Judge the artifacts of each criterion together, with a fingerprint of each", keeps a fingerprint of the implementation and the tests linked to a criterion, so that a change to their code makes the judgment stop counting.
A `kukw:` comment links the declaration or the command directly below it, and Kukw reads only the lines of the comments, not the code below them.
A test can be more than one command, such as a `run_cmd` below a linked `#guard` in Lean, and the commands below the first one are not linked.
A comment can also stand inside the code of a declaration, such as above a method of a class.
This was asked in [#115](https://github.com/Double-oxygeN/kukw/issues/115).
Which lines of code does the fingerprint of a link cover?

## Decision Drivers

* The fingerprint covers all the code that the link stands for, such as every command of one test.
* What a link links does not change: the declaration or the command directly below it.
* The range is found from the comments and the indentation alone, the same way in every language, without parsing the language.
* A multi-line string or a continuation line does not end a range too early.
* A link inside the code of another link, such as a method of a linked class, does not end the outer range.

## Considered Options

* The range of a link starts at its comment and ends before the next `kukw:` comment at the same or a lesser indentation, before a `kukw: end` comment, or at the end of the file
* The range of a link is the declaration or the command directly below it, as a parser of the language finds it
* The range of a link ends before the first line with a lesser indentation than its comment, or before the next `kukw:` comment

## Decision Outcome

Chosen option: "The range of a link starts at its comment and ends before the next `kukw:` comment at the same or a lesser indentation, before a `kukw: end` comment, or at the end of the file", because it is found the same way in every language, covers every command of a test that one comment links, and nests ranges without parsing the code.

- A `kukw: end` comment trims a range, such as before a helper that no link stands for. It is the exception to the rule that a `kukw:` comment stands directly above what it links. Kukw reports a `kukw: end` that ends no range. Which of the open ranges a `kukw: end` ends is decided in [#116](https://github.com/Double-oxygeN/kukw/issues/116).
- A comment with a deeper indentation starts a range inside the outer range, and does not end it. Code in an inner range is also in the outer range.
- A line of code with a lesser indentation does not end a range.
- The form of `kukw: end` is stated by the requirement of the form of a `kukw:` comment, and the range of a link in [docs/trace-links.md](../trace-links.md), when [#116](https://github.com/Double-oxygeN/kukw/issues/116) is implemented.

### Consequences

* Good, because the commands of a test below one comment, such as a `run_cmd` below a `#guard`, are in the range of its link.
* Good, because a comment that stands above a method of a class that is not linked keeps linking only the method.
* Bad, because without a `kukw: end`, the range of the last link of a file runs to the end of the file, over code that the link does not stand for, such as a helper: a change to that code makes the judgment stop counting.
* Bad, because a helper outside every range, such as a function that tests call, is covered by no fingerprint.

## Pros and Cons of the Options

### The range of a link starts at its comment and ends before the next `kukw:` comment at the same or a lesser indentation, before a `kukw: end` comment, or at the end of the file

* Good, because it needs only the lines of the comments and their indentation.
* Bad, because a range can cover more than the link stands for, unless a `kukw: end` trims it.

### The range of a link is the declaration or the command directly below it, as a parser of the language finds it

* Good, because the range is exactly what the link links.
* Bad, because Kukw has to parse every target language, and the other commands of one test stay outside the range.

### The range of a link ends before the first line with a lesser indentation than its comment, or before the next `kukw:` comment

* Good, because it ends a range at the end of an indented block without a `kukw: end`.
* Bad, because a multi-line string or a continuation line with a lesser indentation ends the range too early.
