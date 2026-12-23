# Trace links from the code of a target project

The implementation and the tests of a target project, Kukw included, link to the acceptance criteria they serve, the implementation also to the terms of the glossary whose meaning it carries, and both to the spec declarations they follow and check, with `kukw:` line comments.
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

A comment has two sides. Before the semicolon, it names what the code is responsible for or what the test checks: criteria, and terms after `implements`. After the semicolon, it names the declarations of the specs that the code follows or whose claims the test checks, if there are any.
A criterion is written `<ID>.<name>`, and a term by its reference name, so that the two are told apart by their form. One comment may name both.
See the [interim arrangements](../ROADMAP.md#interim-arrangements) for what Kukw does not read or report yet.

What the implementation names depends on what the code does:

| The code | Names | Example |
| --- | --- | --- |
| carries the meaning of a term that a spec defines | the term, and the definition | `implements used_id; follows Ids.used` |
| carries the meaning of a term that no spec defines | the term | `implements not_built` |
| decides a behavior that a spec formalizes | the criterion, and the declaration that it follows | `implements CORE_001.semantic_version; follows Version.render` |
| decides a behavior that no spec formalizes, such as what a command prints | the criterion | `implements CORE_001.prints_version` |
| does both | the terms and the criteria | `implements used_id, CORE_002.shows_next` |
| only follows a helper of a spec | the criterion or the term that it helps with, and the helper | `implements CORE_001.semantic_version; follows Version.digits` |
| only passes work on to other code | nothing: it needs no comment | |

- The implementation names the acceptance criteria and the terms of the [glossary](formal-base.md#glossary) that it implements, after `implements`, never a requirement alone, and the spec declarations that it follows, such as a function of a spec or an action of a Veil model, after `follows`.
- When code would name many criteria, choose what fits the case: name the criteria, name a term, split the code, or state a behavior that several requirements repeat only once. When neither a criterion nor a term fits, either the code needs no link, or a criterion or a term is missing.
- A test names the acceptance criteria that it checks, after `tests`, and the theorems and properties of a spec whose claims it checks with representative values, after `checks`; this holds also for a test that runs the program as a user does. A test may name a criterion at any verification level, such as one at `proved` whose spec it checks in this way.
- A named spec declaration does not have to be linked to a criterion or a term. When it is, the code that follows it names what it carries of these criteria and terms. Kukw reports code that leaves one out: the code has to name it, the declaration is linked to the wrong one, or the declaration is linked to several and the code carries only some of them, which needs no change.
- When a requirement is withdrawn, the comments that link to it are removed with it.
