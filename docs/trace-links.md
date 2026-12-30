# Trace links from the code of a target project

The implementation of a target project, Kukw included, links to the declarations of the specs that it follows, and the tests link to the acceptance criteria that they check and to the claims of the specs, with `kukw:` line comments.
This document describes how a project writes them, as far as the requirements of Kukw do not state it.
The requirements of Kukw are in [formal/Requirements/](../formal/Requirements/), and are named below by their IDs.
Specs link to criteria, and to the terms of the [glossary](formal-base.md#glossary), with `formalizes` instead, as `TRACE_001` and `TRACE_006` state.

<a id="what-kukw-reads"></a>

## What Kukw reads

- The form of a `kukw:` comment is stated by `TRACE_004`: the marker `kukw:`, then `follows` with the names of spec declarations; or `tests` with acceptance criteria and, after a semicolon, `checks` with the names of spec declarations; or `end` alone, which links nothing (see [What a comment covers](#what-a-comment-covers)).
- Kukw reads the comments of the files that the setting `code` of `kukw.config.toml` names, each with its line comment, as `PROJ_002` states, and checks them as `TRACE_005` states. It also reports the formalized criteria of whose predicates, functions and actions no implementation follows one, the declarations linked to a term that no implementation follows, the terms that no criterion refers to, and the terms that have more than one declaration, or none although a criterion needs it, or one that the propositions of such a criterion do not use, as `TRACE_007` states, and the comments whose range is wrong, as `TRACE_008` states.
- Kukw reads every line of these files whose text, after leading whitespace, starts with the line comment and the marker, also in a string or a block comment. A line of a fixture or an example that would start this way is written another way, such as in a string of its own.

<a id="placement"></a>

## Where a comment stands

A `kukw:` comment stands on a line of its own that holds only the comment, directly above what it links, and above its doc comment if it has one.
It links a declaration, a command, or a named part of a declaration, such as a field or a constructor of a type or a column of a table, because a part alone may represent what a term names.
It does not link a line inside a function: code there that corresponds to a definition is linked once it is a declaration of its own, and until then review finds it.
At most one such line stands above a declaration, a command or a part. A test that would need several, such as to pair groups of the criteria that it checks with the spec declarations whose claims it checks for them, is split into tests that each need one.
A language other than Lean uses its own line comment, such as `#` in Python, directly above a function, a method or a class.

```lean
-- kukw: follows Version.render
/-- Renders a version. -/
def render (v : Version) : String := ...

-- kukw: tests CORE_001.semantic_version; checks Version.render_isSemVer
#guard ...

structure User where
  name : String
  -- kukw: follows Users.LastLogin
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
-- kukw: follows Users.User
structure User where
  name : String
  -- kukw: follows Users.LastLogin
  /-- When the user logged in last, as Unix time. -/
  lastLogin : UInt64
  -- kukw: end
  email : String
```

The `kukw: end` has the indentation of the field, so it ends the range of the field, and not that of the structure, which covers all of it.
Without it, the range of the field would cover `email` too, and what is below the structure up to the next `kukw:` comment.
`kukw show-requirements` shows the first and the last line of each range.

<a id="what-a-comment-names"></a>

## What a comment names

The implementation names what it follows, and a test names what it checks:

- **The implementation** names after `follows` the declarations of the specs that it corresponds to, and nothing else. Which criteria and which term they serve is found from the specs: a proposition that uses the declaration formalizes the criteria, and a spec links it to the term.
- **A test** names after `tests` the acceptance criteria that it checks, written `<ID>.<name>` and never a requirement alone, and after `checks` the theorems and properties of a spec whose claims it checks with representative values; this holds also for a test that runs the program as a user does. A test may name a criterion at any verification level, such as one at `proved` whose spec it checks in this way. A declaration after `checks` does not have to be linked to anything.

```mermaid
flowchart LR
    criterion["Criterion"] -- "refers to" --> term["Term"]
    claim["Theorem or property"] -- "formalizes" --> criterion
    claim -- "uses" --> declaration["Type, definition, action<br/>or component of the state"]
    declaration -- "represents" --> term
    code["Code"] -- "follows" --> declaration
    test["Test"] -- "tests" --> criterion
    test -- "checks" --> claim
```

What a comment names depends on what the code corresponds to:

| The code | Names after `follows` | Example |
| --- | --- | --- |
| represents a thing or a value that a term names, such as a type, a field or a constructor of a type, a column of a table, or a function that gives all values of the type | the type that a spec links to the term | `follows Cargo.TrackingNumber` |
| records what a component of the state of a Veil model holds, such as a table or a column | the component | `follows Warehouse.reserved_for` |
| represents what a type of a spec holds together, such as a record of several things or the cases of a result, when the type represents no term | the type | `follows Reports.Problem` |
| does or decides what a definition of a spec says | the definition, or the action of a Veil model, also when it represents a term | `follows Version.render` |
| makes what the specs take as given, such as what a file has | nothing | |
| writes a result of the specs as text | nothing | |
| decides a behavior that no spec formalizes, such as what a command prints | nothing | |
| treats a term that no spec has a declaration for | nothing | |
| only passes work on to other code | nothing | |

- The form of the code does not decide what it corresponds to, and Kukw does not read its language. Review checks that a comment names what fits.
- Code corresponds to a type of a spec when one can say, for each value of the type of the spec, what in the code represents it. The two need not be built in the same way, and a type of the code need not carry the constraint of the other: the function that ensures it follows the definition that states it.
- Code corresponds to a component of the state when one can say how what it records is read, to tell whether the component holds. The two need not be stored in the same way: a column `order_id` of the items, which is empty for an item that is not reserved, follows `reserved_for : item → order → Bool`, because the item is reserved for the order in this column, and for no other. Such a column can record only one order for an item, so a proof has to exclude more, such as `reserved_for i o ∧ reserved_for i p → o = p`.
- Code without a comment is not less checked: what it does is stated by criteria at `tested`, and the tests run it. When such a test fails, its criterion, its output and the last changes lead to the cause, which may be anywhere on the path that the test runs.
- Neighboring declarations that follow the same definition have one comment, whose [range](#what-a-comment-covers) covers them.

<a id="code-and-definitions"></a>

## Code and definitions

Code that a spec has a counterpart for names it after `follows`, so that a reader compares the two side by side.
The proofs speak of the spec, and nothing else connects them to the code.

- **What can be named.** Code can follow the declarations that the specs link to terms, the definitions and the types that the propositions of a criterion use, directly or through other definitions and types, the actions, the initializer and the components of the state and the theory of the Veil model of a linked property, and the other declarations of a Veil model that a spec links to a criterion, as `TRACE_005` states. What claims something, such as a theorem, a property, an assumption or a trusted invariant, is not among them, and neither is a field or a constructor of a type, unless it represents a term, nor what only Veil names, such as the class that it makes for an `enum`. Kukw reports any other name.
- **What has to be named.** For each criterion at `modelChecked` or `proved`, some code follows a predicate, a function or an action that its propositions write themselves, or, when a property writes no action, any action of its model, and for each declaration linked to a term, some code follows it, as `TRACE_007` states. Until then `kukw check-links` fails, also when the specs and the proofs are complete: the requirement is not met yet. A type, a component of the state, and a helper that only another definition uses can be followed too, but do not show that the criterion is implemented: a record of something says nothing of what the code does. When the propositions of a criterion write no predicate, function or action, state one about what the code decides, such as the predicate of a constraint. A type or a component that no code follows is no error.
- **When code has no definition.** The specs start from values that they take as given, and end before a result is shown. Code that makes such a value, or shows a result, is not covered by a proof, and has no `follows`. What it does is stated by a criterion of its own at `tested`, so that Kukw asks for a test. The text of a spec names the criterion of each value that it takes as given; Kukw cannot find one that is missing.
- **When it corresponds.** Code corresponds to a definition when it would have to be changed if the definition were changed. The counterpart of a function that the code only calls is not named.
- **One to one.** Normally one piece of code corresponds to one definition. When it does not, first ask whether the code or the spec can be split or joined. There can be a reason not to, such as two specs that state the same behavior in different ways, or types that represent something differently. Then a comment names several definitions, or several comments name the same one. When several pieces of code each do all of what one definition says, review considers whether they should share code.

Whether the code says the same as the definition is judged in review.
