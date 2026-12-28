# Trace links from the code of a target project

The implementation and the tests of a target project, Kukw included, link to the acceptance criteria they serve, the implementation also to the terms of the glossary that it treats, and both to the spec declarations they follow and check, with `kukw:` line comments.
This document describes how a project writes them, as far as the requirements of Kukw do not state it.
The requirements of Kukw are in [formal/Requirements/](../formal/Requirements/), and are named below by their IDs.
Specs link to criteria, and to the terms of the [glossary](formal-base.md#glossary), with `formalizes` instead, as `TRACE_001` and `TRACE_006` state.

<a id="what-kukw-reads"></a>

## What Kukw reads

- The form of a `kukw:` comment is stated by `TRACE_004`: the marker `kukw:`, the kind `implements` with acceptance criteria or with terms, or `tests` with acceptance criteria, and, after a semicolon, `follows` or `checks` with the names of spec declarations; or `end` alone, which links nothing (see [What a comment covers](#what-a-comment-covers)).
- Kukw reads the comments of the files that the setting `code` of `kukw.config.toml` names, each with its line comment, as `PROJ_002` states, and checks them as `TRACE_005` states. It also reports the criteria and the terms that no implementation is linked to, the types linked to a term that no implementation follows, the terms that no criterion refers to, and the terms that have more than one type, or none although a criterion needs it, or one that the propositions of such a criterion do not use, as `TRACE_007` states, and the comments whose range is wrong, as `TRACE_008` states.
- Kukw reads every line of these files whose text, after leading whitespace, starts with the line comment and the marker, also in a string or a block comment. A line of a fixture or an example that would start this way is written another way, such as in a string of its own.

<a id="placement"></a>

## Where a comment stands

A `kukw:` comment stands on a line of its own that holds only the comment, directly above what it links, and above its doc comment if it has one.
It links a declaration, a command, or a named part of a declaration, such as a field or a constructor of a type or a column of a table, because a part alone may represent what a term names.
It does not link a line inside a function: code there that treats a term is linked once it is a declaration of its own, and until then review finds it.
At most one such line stands above a declaration, a command or a part. A test that would need several, such as to pair groups of the criteria that it checks with the spec declarations whose claims it checks for them, is split into tests that each need one.
A language other than Lean uses its own line comment, such as `#` in Python, directly above a function, a method or a class.

```lean
-- kukw: implements CORE_001.semantic_version; follows Version.render_isSemVer
/-- Renders a version. -/
def render (v : Version) : String := ...

-- kukw: tests CORE_001.semantic_version; checks Version.render_isSemVer
#guard ...

structure User where
  name : String
  -- kukw: implements last_login
  /-- When the user logged in last, as Unix time. -/
  lastLogin : UInt64
```

```python
# kukw: tests CORE_001.prints_version
def test_prints_version(self):
    ...
```

Kukw reports a comment that covers no code, such as the first of two directly above one declaration. Whether a comment stands above the right code is left to review, and so are two comments with only a doc comment between them.

<a id="what-a-comment-covers"></a>

## What a comment covers

A comment covers a range of lines, which holds the code of its link: a change in the range is a change to the code of the link.
Kukw finds the range from the comments and their indentation alone, in the same way in every language, as `TRACE_008` states:

- The range starts at the comment, and ends before the next `kukw:` comment with the same or a lesser indentation, or at the end of the file. Blank lines at its end are not part of it.
- A comment with a deeper indentation starts a range inside the outer one. Its code is in both.
- A line of code does not end a range, also when its indentation is lesser, because it may belong to a string of several lines.
- `kukw: end` ends ranges as the next link would, and starts none. It is the one `kukw:` comment that does not stand above what it links.

A `kukw: end` is needed where the lines below the code of a link do not belong to it, such as after a linked field, or before a helper that no link stands for:

```lean
-- kukw: implements user
structure User where
  name : String
  -- kukw: implements last_login
  /-- When the user logged in last, as Unix time. -/
  lastLogin : UInt64
  -- kukw: end
  email : String
```

The `kukw: end` has the indentation of the field, so it ends the range of `last_login`, and not that of `user`, which covers the whole structure.
Without it, the range of `last_login` would cover `email` too, and what is below the structure up to the next `kukw:` comment.
`kukw show-requirements` shows the first and the last line of each range.

<a id="what-a-comment-names"></a>

## What a comment names

A comment has two sides. Before the semicolon, it names what the code is responsible for or what the test checks: criteria, and terms after `implements`. After the semicolon, it names the declarations of the specs that the code follows or whose claims the test checks, if there are any.
A criterion is written `<ID>.<name>`, and a term by its reference name, so that the two are told apart by their form. A comment names criteria or terms, not both.

A criterion refers to terms, and the proposition that formalizes the criterion uses the types that the specs link to these terms ([docs/formal-base.md](formal-base.md#use-of-types)).
A link to a term shows how the system treats what the term names, such as the type that represents it, and not that the code can decide what the term applies to ([docs/formal-base.md](formal-base.md#links-to-terms)). A comment of the implementation stays in one of these layers:

```mermaid
flowchart LR
    criterion["Criterion"] -- "refers to" --> term["Term"]
    claim["Theorem or property"] -- "uses" --> type["Type"]
    claim -- "formalizes" --> criterion
    type -- "represents" --> term
    behavior["Code of the behavior"] -- "implements" --> criterion
    behavior -- "follows" --> claim
    meaning["Code of the term"] -- "implements" --> term
    meaning -- "follows" --> type
```

What the implementation names depends on what the code does:

| The code | Names | Example |
| --- | --- | --- |
| represents or treats what a term names, and a spec does too | the term, and the type that the spec links to it | `implements used_id; follows Ids.UsedId` |
| represents or treats what a term names, and no spec does | the term | `implements last_login` |
| decides a behavior that a spec formalizes | the criterion, and the theorem or the property that formalizes it, or another declaration linked to the criterion where its verification level allows one ([docs/formal-base.md](formal-base.md#verification-levels)) | `implements CORE_001.semantic_version; follows Version.render_isSemVer` |
| decides a behavior that no spec formalizes, such as what a command prints | the criterion | `implements CORE_001.prints_version` |
| does both | it is split, or it calls the code of the term, so that each part names its own | |
| follows a helper of a spec that is linked to nothing | the criterion or the term that it helps with, without the helper; or the helper is linked to a term of its own | `implements CORE_001.semantic_version` |
| only passes work on to other code | nothing: it needs no comment | |

- The implementation names the acceptance criteria or the terms of the [glossary](formal-base.md#glossary) that it implements, after `implements`, never a requirement alone, and the spec declarations linked to them that it follows, after `follows`: for a term, such as a type of a spec or an action of a Veil model, and for a criterion, such as a theorem or a property.
- When code would name many criteria, choose what fits the case: name the criteria, name a term, split the code, or state a behavior that several requirements repeat only once. When neither a criterion nor a term fits, either the code needs no link, or a criterion or a term is missing.
- A test names the acceptance criteria that it checks, after `tests`, and the theorems and properties of a spec whose claims it checks with representative values, after `checks`; this holds also for a test that runs the program as a user does. A test may name a criterion at any verification level, such as one at `proved` whose spec it checks in this way.
- A declaration after `follows` is linked to one of the criteria or the terms that the comment names. Kukw reports one that is not as an error, and so a comment that names a requirement alone, or both a criterion and a term. A declaration after `checks` does not have to be linked to anything.
- Every criterion, at every verification level, and every term has an implementation that names it. Until it has, `kukw check-links` fails, also when the specs and the proofs are complete: the requirement is not met yet.
- When a requirement is withdrawn, the comments that link to it are removed with it.
