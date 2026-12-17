# The formal base of a target project

The formal base of a target project is its clarified requirements and its specs, which Kukw builds and checks as a Lean package of their own (see the [terminology](vision.md#terminology)).
This document describes its form for every target project, Kukw included, as far as the requirements of Kukw do not state it.
The requirements of Kukw are in [formal/Requirements/](../formal/Requirements/), and are named below by their IDs.

<a id="directory"></a>

## Directory

The formal base is in the directory `formal/` at the root of the project, or in the directory that the setting `formalDir` of `kukw.config.toml` sets, as `PROJ_001` states.
The names and the layout inside the directory are the same in every project, so that Kukw finds them without a configuration.

`.kukw/` is the directory at the root of the project where Kukw keeps its local working state and cache.
It is ignored by version control, and nothing tracked is stored in it.

<a id="layout"></a>

## Layout

| Path in the directory | Holds |
| --- | --- |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The configuration of the Lake package. It depends on Kukw, which also provides Veil. |
| `Requirements.lean`, `Requirements/` | The library `Requirements`: the clarified requirements of the project, one module `Requirements/<Area>.lean` for each requirement area (see [Requirements](#requirements)). |
| `Specs.lean`, `Specs/` | The library `Specs`: the specs of the project (see [Specs](#specs)). A project without specs has no `Specs.lean`. |

- `Requirements` and `Specs` are the default targets of the package, and each builds every module in its directory, also one that its root module does not import. So building the formal base runs every model check and every proof.
- The root modules `Requirements.lean` and `Specs.lean` import every module of their library. The `kukw` commands read only the modules that the root modules import, as `REQ_001`, `TRACE_003` and `CHECK_001` state.
- The module names `Requirements` and `Specs` must be unique among the packages of a build.

<a id="imports"></a>

## Imports

```mermaid
flowchart BT
    kukw["Kukw (with Veil)"]
    req["Requirements"]
    specs["Specs"]

    req --> kukw
    specs --> kukw
    specs --> req
```

An arrow points from a library to a library it may import.

- `Requirements` imports from Kukw only the commands that declare requirements, `Kukw.Requirement`, and does not import Veil, so that requirements are built without Veil.
- `Specs` imports Veil, the requirements its links need, and from Kukw only what Kukw provides for writing specs, such as `Kukw.TraceLink`.
- A spec does not import the implementation it models: the implementation follows the model, not the other way round.
- The implementation and the tests of the project do not depend on the formal base. They live where the language of the project puts them, and link to the requirements with trace links, as `TRACE_004` states, not by importing them.

<a id="lean-module-system"></a>

## Lean's module system

- Every Lean file of the formal base uses Lean's module system: it starts with `module`.
- The `requirement_area`, `requirement` and `withdrawn_requirement` commands make public declarations with their values exposed, so that specs can refer to them and read them. They also work in files that do not use the module system.
- A module of `Requirements` imports `Kukw.Requirement` with `public import`, and a module of `Specs` that holds a Veil model imports Veil with `public import Veil`.

<a id="requirements"></a>

## Requirements

A clarified requirement is a Lean declaration made with the `requirement` command of `Kukw.Requirement`, in the module of its area:

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .proved
  acceptance
    /-- When `kukw --version` is run, Kukw prints `kukw` followed by its version on standard output. -/
    criterion prints_version tested "the output is at the boundary of the model"
      when "`kukw --version` is run"
      shall "print `kukw` followed by its version on standard output"
    /-- Kukw shows its version in the form of Semantic Versioning. -/
    criterion semantic_version formalized
      shall "show its version in the form of Semantic Versioning"
```

- The doc comment is the statement of the requirement. The commands reject a requirement without a statement.
- `title` is a short title, and `formalLevel` is the formal level decided during clarification: `none`, `specified`, `modelChecked` or `proved`.
- `acceptance` declares the acceptance criteria, with their names, marks and patterns, as `REQ_003` and `REQ_005` state (see [Acceptance criteria](#acceptance-criteria)).
- `title`, `formalLevel` and `acceptance` are written in this order.
- During clarification, each criterion of a requirement whose decided formal level is "specified" or higher is marked `formalized`, when a spec formalizes it, or `tested` with the reason why it is not, such as the boundary of the model. A criterion is marked `tested` only when it cannot be formalized well, not because it is easier to test. The criteria of a requirement whose formal level is "none" are not marked.
- A requirement holds nothing else: no stage, no version, no origin and no links to its artifacts. Its status is tracked outside it, and its artifacts link to it.
- The statement and the criteria explain the requirement on their own. What was learned during clarification is written into them; the questions themselves are not recorded. A requirement that becomes complex is split into simpler requirements.
- A requirement that is no longer wanted is withdrawn with `withdrawn_requirement`, as `REQ_002` states. A withdrawal is never removed, and a requirement leaves the module of its area only by being withdrawn; Kukw cannot detect a violation of either rule.

<a id="acceptance-criteria"></a>

### Acceptance criteria

Each acceptance criterion is written in a pattern of [EARS](https://alistairmavin.com/ears/) (Easy Approach to Requirements Syntax), whatever the decided formal level of its requirement, as `REQ_005` states.
After its name and its mark, a criterion gives the keywords of its pattern, each followed by a string, the text of its slot:

| Keyword | Slot | Pattern |
| --- | --- | --- |
| `where` | A feature that the response depends on. | Optional feature |
| `while` | A state in which the response applies. | State-driven |
| `when` | An event that triggers the response. | Event-driven |
| `if` | An unwanted behavior, such as an error of the user, that triggers the response. | Unwanted behavior |
| `shall` | What the system does. | Ubiquitous, when it is the only keyword |

- The keywords come in the order of the table, and every keyword but `shall` may be left out. A criterion has at most one of `when` and `if`. There is no `then` after `if`.
- There is no slot for the system: the subject of every criterion is the system whose requirement it is, and the slot after `shall` holds what it does, such as `"report an error"`.
- The keywords are fixed, and the text of the slots may be in any language.
- The doc comment summarizes the criterion in natural, readable text, in the language of the project, rather than repeating its slots. It can be read on its own. It may leave out details that the slots state, but it does not contradict them or claim more than they do.

The criteria are written as follows:

- A criterion states only behavior that a user of the system observes. How the system works inside, such as the function that reads an ID, is left to the specs.
- A form that a user writes or reads, such as the syntax of a declaration or the form of an ID, is stated as a pair of criteria in one requirement: a criterion that the system accepts the form, "accept as the … a …", which is Ubiquitous, or State-driven when the form applies only in a state, and an Unwanted criterion, with the same state, that anything else is an error. Other criteria refer to the form through that behavior, such as "the ID that `requirement` accepts as the ID of a requirement".
- A term is written out in each criterion that uses it, rather than defined once.
- A criterion states one claim, so that a property, a theorem or a test can be linked to it on its own: one condition, with one or more responses of the same mark. Responses with different marks, such as a response that is formalized and one that is tested, are split into two criteria with the same condition. Together, the criteria cover the statement.

<a id="ids-and-areas"></a>

### IDs and areas

- A requirement gets its ID when it is clarified, that is, when it is declared. An ID is never changed or reused.
- An ID is a Lean identifier: the prefix of a declared area, an underscore, and a number padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`. Each number has only this one form, so that `CORE_001` and `CORE_0001` cannot both be declared, as `REQ_004` states. The ID is the name of the declaration, and it is written in the same form everywhere, in Lean and in other languages.
- Numbers are given in sequence within an area, as `REQ_001` states: `kukw next-id <AREA>` shows the next ID.
- A project declares each of its areas once, with `requirement_area <PREFIX>` in the module of the area, whose doc comment describes the area and is not empty. The prefix is an upper-case letter from `A` to `Z` followed by such letters and digits, as `REQ_004` states.
- The commands reject an ID of another form, an ID whose area is not declared, and an ID or an area that is already declared, also in another module.

<a id="specs"></a>

## Specs

A spec formalizes acceptance criteria of requirements.
Each module of `Specs` holds one of these, and is named after what it models, such as `Specs/RequirementRegistry.lean`, not after a requirement area, because one spec may serve requirements of several areas:

- **A Veil model** of a part of the system, such as a component or a protocol, together with its properties, its model checks and the proofs of its properties, in one `veil module … end` block. Veil is used for transition systems, and where model checking is wanted.
- **The Lean definitions** of one part of the system, such as functions on data and formats, and the theorems about them, proved by hand. Such a module does not need to import Veil.

A requirement may be formalized by a Veil model and Lean definitions together.
A Lean spec has no model check, so a requirement formalized only in Lean is decided as "specified" or "proved".

- The library `Specs` sets the option `veil.smt.trust` to `false`, so that Veil reconstructs a Lean proof from every result of the SMT solver instead of trusting it, and `veil.violationIsError` to `true`, so that a failed model check or proof is an error and fails the build. A spec does not change either option.
- A goal that Veil cannot reconstruct is proved by hand, or, in the proofs of a requirement whose decided formal level is below "proved", left as `sorry`.
- A spec links the declarations that formalize a criterion with `formalizes`, as `TRACE_001` states. The proofs of a requirement to be proved are found from these links, as `TRACE_002` states, and checked by `kukw check-axioms`, as `CHECK_001` states.
