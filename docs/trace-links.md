# Trace links from the code of a target project

The implementation and the tests of a target project, Kukw included, link to the requirements and the acceptance criteria they serve, and to the spec declarations they follow and check, with `kukw:` line comments.
This document describes how a project writes them, as far as the requirements of Kukw do not state it.
The requirements of Kukw are in [formal/Requirements/](../formal/Requirements/), and are named below by their IDs.
Specs link to criteria with `formalizes` instead, as `TRACE_001` states, and to the terms of the [glossary](formal-base.md#glossary).

<a id="what-kukw-reads"></a>

## What Kukw reads

- The form of a `kukw:` comment is stated by `TRACE_004`: the marker `kukw:`, the kind `implements` or `tests` with its references, and, after a semicolon, `follows` or `checks` with the names of spec declarations.
- Kukw reads the comments of the files that the setting `code` of `kukw.config.toml` names, each with its line comment, as `PROJ_002` states, and checks them as `TRACE_005` states.
- Kukw reads every line of these files whose text, after leading whitespace, starts with the line comment and the marker, also in a string or a block comment. A line of a fixture or an example that would start this way is written another way, such as in a string of its own.

<a id="placement"></a>

## Where a comment stands

A `kukw:` comment stands on a line of its own that holds only the comment, directly above the declaration or the command that it links, and above its doc comment if it has one.
At most one such line stands above a declaration or a command. A test that would need several, such as to pair groups of the criteria that it checks with the spec declarations whose claims it checks for them, is split into tests that each need one.
A language other than Lean uses its own line comment, such as `#` in Python, directly above a function, a method or a class.

```lean
-- kukw: implements CORE_001.semantic_version; follows Version.render
/-- Renders a version. -/
def render (v : Version) : String := ...

-- kukw: tests CORE_001.semantic_version; checks Version.render_isSemVer
#guard ...
```

```python
# kukw: tests CORE_001.prints_version
def test_prints_version(self):
    ...
```

Kukw does not check where a comment stands: review does.

<a id="what-a-comment-names"></a>

## What a comment names

- The implementation names the acceptance criteria and the terms of the [glossary](formal-base.md#glossary) that it implements, after `implements`, never a requirement alone, and the spec declarations that it follows, such as a function of a spec or an action of a Veil model, after `follows`.
- Code that carries the meaning of a term, such as a function that decides whether an ID is used, names the term, also when no spec defines it. Code that decides a behavior, such as what a command prints, names the criterion that states it. Code that only passes work on to other code needs no comment.
- When code would name many criteria, choose what fits the case: name the criteria, name a term, split the code, or state a behavior that several requirements repeat only once. When no criterion fits, either the code needs no link, or a criterion is missing.
- A test names the acceptance criteria that it checks, after `tests`, and the theorems and properties of a spec whose claims it checks with representative values, after `checks`; this holds also for a test that runs the program as a user does. A test may name a criterion at any verification level, such as one at `proved` whose spec it checks in this way.
- A named spec declaration does not have to be linked with `formalizes`.
- When a requirement is withdrawn, the comments that link to it are removed with it.
