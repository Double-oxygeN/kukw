# Contributing to Kukw

Thank you for contributing to Kukw.
This document describes how the development of Kukw itself is organized.
It applies to this repository only: projects that adopt Kukw are not required to use GitHub or to follow these rules.

Read [docs/vision.md](docs/vision.md) first for the ideas behind Kukw.
AI agents must also follow [AGENTS.md](AGENTS.md).

<a id="where-information-lives"></a>

## Where information lives

Information is separated by how often it changes.

| Category | What | Where |
| --- | --- | --- |
| A: Fluid | Draft requirements, themes, open questions, bugs, tasks, and their status; the scope of a milestone, the order of its work and its own exit criteria (the exit criteria that every milestone has are in [Planning](#planning)); decisions that are not recorded in a decision record (see [Moving information from A to B](#moving-information-from-a-to-b)) | GitHub: Issues, sub-issues, labels, milestones and their descriptions, pull request descriptions |
| B: Stable | Vision, rules, the cases that clarification goes through, the form of the formal base and of trace links from code, decision records, requirements, specs, proofs | This repository: [docs/vision.md](docs/vision.md), this file, [AGENTS.md](AGENTS.md), [docs/clarification.md](docs/clarification.md), [docs/formal-base.md](docs/formal-base.md), [docs/trace-links.md](docs/trace-links.md), [docs/decisions/](docs/decisions/), templates, and the requirement and spec files |
| C: Time-bound | The v1.0 goal, the goal of the current milestone and of the next milestone, the current state, interim arrangements, decisions to revisit | [ROADMAP.md](ROADMAP.md) only |

Rules:

- Category B documents do not contain time-bound statements (such as "until v0.1" or "once X exists"). They link to the relevant section of [ROADMAP.md](ROADMAP.md) instead.
- Category C information is written only in [ROADMAP.md](ROADMAP.md). When a milestone is closed, its goal is no longer time-bound: it leaves [ROADMAP.md](ROADMAP.md) and is kept in the description of its GitHub Milestone (see [Making a release](#making-a-release)).
  Other documents link to its sections, never to individual entries in them.
  When an interim arrangement ends, its entry is removed, and the stable documents need no change.
  When a decision to revisit is reconsidered, any resulting change is made as described in [Decisions](#decisions).
- Category A information is not copied into the repository. Documents only say where on GitHub to find it.

<a id="moving-information-from-a-to-b"></a>

### Moving information from A to B

Information moves into the repository when its ambiguity is resolved:

```mermaid
flowchart LR
    subgraph A["A: GitHub"]
        issue["Requirement Issue<br/>(draft requirement)"]
        q["Open question Issue"]
    end
    subgraph B["B: Repository"]
        req["Requirement<br/>(+ spec, proof)"]
        dr["Decision record"]
    end
    issue -- "clarified" --> req
    q -- "decided" --> dr
```

- **Requirements.** When a draft requirement is clarified, its Issue gets `stage: clarified`, and its content moves into the repository, whether or not it will be formalized (see [Writing a requirement](#writing-a-requirement)). The pull request that adds the requirement links the Issue it was clarified from, and the requirement records the verification level decided for each of its acceptance criteria during clarification. From then on, the repository is the source of truth for the content. See the [interim arrangements](ROADMAP.md#interim-arrangements) for any gaps in this process.
- **Status.** The status of a requirement is tracked with the `stage:` label of its Issue, also after its content has moved into the repository. A maintainer closes the Issue by hand when the requirement has `stage: validated` and each of its criteria has reached its decided verification level, and reopens it when a finding sends the requirement back (see [Validating a requirement](#validating-a-requirement)). When the ID of a requirement is withdrawn (see [Writing a requirement](#writing-a-requirement)), a maintainer closes the Issue of the requirement with the `wontfix` label and a comment that links to the pull request that withdraws the ID.
- **Open questions.** When an open question is decided, the decision is recorded in a decision record if it falls under [Decisions](#decisions), and in the Issue otherwise. The Issue is then closed with a link to where the decision is recorded.
- **Decisions in pull requests.** A decision made while working on or reviewing a pull request, and not coming from an open-question Issue, is recorded in a decision record if it falls under [Decisions](#decisions), and in the pull request description (or in the linked Issue) otherwise. Review threads alone are not a record.

<a id="planning"></a>

## Planning

```mermaid
flowchart LR
    themes[("Themes<br/>(unordered)")]
    plan["Plan the next milestone<br/>(pick scope, assign version)"]
    current["Current milestone"]
    review["Review<br/>(dogfooding, feedback)"]
    goal{"v1.0 goal met?"}
    release(["v1.0"])

    themes --> plan --> current --> review --> goal
    goal -- no --> themes
    goal -- yes --> release
    review -. "add / split / drop themes" .-> themes
```

- **v1.0 goal.** Defined in [ROADMAP.md](ROADMAP.md#v1-goal). A change to it is recorded in a decision record.
- **Current milestone.** The milestone being worked on is planned in detail. It has a version number, a goal, a scope and exit criteria. Its goal is stated in [ROADMAP.md](ROADMAP.md#current-milestone). Its scope, the order of its work and the exit criteria of that milestone alone are stated in the description of its GitHub Milestone (see [Milestones](#milestones)).
- **Themes.** Planned work is grouped into themes. A theme is an Issue labeled `type: theme`, and the work that belongs to it is attached as sub-issues. Themes have no milestone, no version number and no fixed order, and they may be added, split, merged or closed at any time. Sub-issues of a theme are scheduled individually (see [Milestones](#milestones)).
- **Planning the next milestone.** When the current milestone is about to be completed, the next one is planned: its scope is taken from one or more themes based on feedback from the current one, and it gets the next version number. A GitHub Milestone is created for it, with its scope, the order of its work and its own exit criteria in its description, and the plan is proposed in a pull request that adds a "Next milestone" section with its goal to [ROADMAP.md](ROADMAP.md), next to the current milestone. When the current milestone is closed and released, the "Next milestone" section replaces the "Current milestone" section.
- **The whole cycle from the start.** Every milestone leaves the whole Kukw cycle runnable, even if some steps are done by hand. Milestones automate or deepen steps; they do not add steps one after another.
- **Dogfooding gate.** A milestone is done only when its features exist for every target project and have been used on Kukw's own requirements.
- **Exit criteria.** Every milestone has these exit criteria, in addition to those in the description of its GitHub Milestone: every Issue of its GitHub Milestone is closed; every requirement of the milestone is validated and each of its criteria has reached its decided verification level; the features of the milestone are used on Kukw's own requirements and, where they check something, in the CI of this repository; CI is green.

## Workflow overview

Kukw is developed with its own cycle (see [docs/vision.md](docs/vision.md#the-kukw-cycle)).
How much of it is supported by Kukw itself depends on the bootstrapping level stated in the [current state](ROADMAP.md#current-state).

1. **Open an Issue.** New behavior starts as a requirement Issue. Wrong or unexpected behavior is a bug Issue. Other work is a task Issue.
2. **Clarify.** Discuss open points in the Issue until the requirement is clear, and check its acceptance criteria against the accepted decisions it touches, which the Issue lists under "Related decisions". Go through the [cases outside normal use](docs/clarification.md#cases-outside-normal-use), and list those that are left out on purpose, each with a short reason, under "Cases left out" in the Issue. Then move it into the repository (see [above](#moving-information-from-a-to-b)).
3. **Work in a branch** and open a pull request that links the Issue.
4. **Review and merge.** A maintainer review and passing checks are required.
5. **Validate.** A requirement that has reached `stage: implemented` is validated on `main` (see [Validating a requirement](#validating-a-requirement)).

Small fixes (typos, broken links) and the pull requests that set the version for a release (see [Making a release](#making-a-release)) may skip the Issue.

## Issues

### Types

| Type | Use for | Template |
| --- | --- | --- |
| Requirement | New or changed behavior of Kukw | `Requirement` |
| Bug | Behavior that is wrong or unexpected, whether or not it contradicts a written requirement or spec | `Bug report` |
| Task | Infrastructure, refactoring, documentation, research | `Task` |
| Theme | A group of related work, attached as sub-issues | `Theme` |

An open question is an Issue of any type labeled `needs: decision`.

<a id="labels"></a>

### Labels

| Group | Meaning |
| --- | --- |
| `type:` | Kind of Issue. Exactly one per Issue. |
| `stage:` | How far a requirement has progressed toward delivery: `draft`, `clarified`, `implemented`, `validated`. `draft` is the stage of a [draft requirement](docs/vision.md#terminology), which has no ID yet. Only on requirement Issues. Exactly one. `implemented` is set only when implementation and tests exist and each acceptance criterion of the requirement has reached its decided verification level. A requirement goes back to an earlier stage as described in [Validating a requirement](#validating-a-requirement). |
| `scope:` | Whether an Issue is about Kukw as a product (`scope: product`) or about how this repository is developed (`scope: repository`). Exactly one per Issue. See [Scope](#scope). |
| `area:` | Part of the project affected. The list of areas is maintained on GitHub. |
| `needs:`, `blocked` | What is needed to move on. |
| `duplicate`, `invalid`, `wontfix` | Why an Issue was closed without being done. |
| `good first issue`, `help wanted` | Issues suited for new contributors, or where help is welcome. |

How strongly each acceptance criterion is to be guaranteed is decided during clarification, as its verification level, which the requirement records ([docs/formal-base.md](docs/formal-base.md#verification-levels)).
That each criterion has reached its decided level is checked when `stage: implemented` is set: `kukw check-links` and `kukw check-axioms` check the links and the proofs that the levels require, and review checks the rest.
For example, a requirement with criteria at `modelChecked` and at `tested` is labeled `stage: implemented` when its spec has passed model checking, its tests pass, and it is implemented, without a proof.

<a id="scope"></a>

### Scope

Kukw is developed with Kukw, so work on Kukw as a product and work on this repository are often mixed. The `scope:` label keeps a product question from being solved only for this repository.

- `scope: product`: Kukw as every [target project](docs/vision.md#terminology) uses it, Kukw itself included. For example: its behavior, the cycle and the formats and rules it reads or enforces, its code and its user documentation.
- `scope: repository`: how this repository is developed. For example: the rules in this file, the Issue and pull request templates, the labels and milestones on GitHub, the CI workflows and scripts that check only this repository, and releases.

The examples do not decide by file: a change to [docs/vision.md](docs/vision.md), [ROADMAP.md](ROADMAP.md) or a decision record can be either. To choose, ask: does it change what Kukw does or decides for a target project, or would a target project other than Kukw need Kukw to provide it too? If so, it is `scope: product`, even when the need comes from Kukw's own development. For example, a check that every trace link names something that exists is something every target project needs from Kukw, so it is product work, although Kukw's own links are the first to be checked. A check of the release tag of this repository is not, although other projects make releases too.

- Each Issue has exactly one `scope:` label. The requirement template sets it; for other Issues, the author adds it, or a maintainer when triaging the Issue. If any part of an Issue is product work, the Issue is `scope: product`, and the work in this repository that follows from it, such as moving Kukw's own trace links to a new form or running a new check in CI, belongs to the same Issue.
- New or changed behavior of Kukw is a requirement Issue and goes through the cycle, also when it comes up in a task, and a decision that falls under [Decisions](#decisions) is recorded in a decision record. Requirement Issues are always `scope: product`.
- A `scope: repository` Issue does not change the behavior of Kukw. If work on this repository needs something that a target project other than Kukw would need Kukw to provide too, open a `scope: product` Issue for it instead of solving it only here, for example in a script in `scripts/`.

<a id="milestones"></a>

### Milestones

The open GitHub Milestones are the current milestone, `v1.0`, and the next milestone from the time it is planned until it becomes the current milestone.

- The description of the GitHub Milestone of the current milestone, and of the next milestone once it is planned, states its scope, the order of its work and the exit criteria of that milestone alone, and links to its goal in [ROADMAP.md](ROADMAP.md). When an Issue is assigned to the milestone or removed from it, the description is updated in the same step if the scope changes. When the milestone is closed, its goal is copied into the description (see [Making a release](#making-a-release)). A change of its scope does not change [ROADMAP.md](ROADMAP.md) unless its goal changes.
- Issues planned for the current milestone are assigned to it.
- From the time the next milestone is planned until it becomes the current milestone, the Issues chosen for it are assigned to it.
- Issues are assigned to `v1.0` only when it is decided that they are done in the v1.0 release itself. Work that the v1.0 goal needs but that may be done in an earlier milestone has no milestone until it is scheduled.
- Theme Issues never have a milestone. Their sub-issues are assigned as above.
- All other Issues have no milestone. Planned work is attached to a theme as a sub-issue; bugs and one-off tasks may stand alone.

<a id="branches"></a>

## Branches

- `main` is always releasable. Nobody pushes to it directly. All changes are merged through pull requests.
- Topic branches are named `<type>/<issue-number>-<short-description>`, for example `feat/123-requirement-format`, or `<type>/<short-description>` when there is no Issue.
  Use the same `<type>` values as commit messages (see below).

<a id="commits"></a>

## Commits

A commit message is a single line that describes the change.
The diff shows the details, and the pull request explains the reasons.

```text
<type>(<optional scope>)<optional !>: <summary in imperative mood>
```

- The line follows [Conventional Commits](https://www.conventionalcommits.org/). Keep it within 72 characters, including the ` (#123)` that GitHub appends to the title of a squash-merged pull request.
- A breaking change is marked with `!` after the type or scope, for example `feat(cli)!: rename the status command`.
- There is no body. The only footer allowed is a `Co-Authored-By:` trailer, which is added when the change was written together with someone else, including an AI agent. When a pull request is squash-merged in the GitHub web interface, GitHub inserts these trailers from the branch's commits.
- If a change cannot be described in one line, consider splitting it.

| Type | Use for |
| --- | --- |
| `feat` | New behavior |
| `fix` | Bug fix |
| `spec` | Requirements, specs, properties |
| `proof` | Lean proofs |
| `test` | Tests |
| `docs` | Documentation |
| `refactor` | Code changes without behavior changes |
| `build` | Build system, dependencies, toolchain |
| `ci` | CI configuration |
| `chore` | Other maintenance |

## Pull requests

- One pull request addresses one Issue, or one coherent part of it.
- Pull requests are squash-merged. The title becomes the commit message on `main`, so it follows the [commit message rules](#commits). Commits on the branch should follow them too.
- The description explains what changed and why. It is the place for anything that does not fit into the title.
- Link the Issue. Use `Closes #123` for bugs and tasks. Use `Refs #123` for requirements, whose Issues are closed by hand (see [Moving information from A to B](#moving-information-from-a-to-b)).
- Fill in the pull request template, including the traceability section.
- Update the `stage:` label of the requirement Issue when the pull request moves it forward, or brings a requirement that went back up to date (see [Validating a requirement](#validating-a-requirement)).

<a id="required-checks"></a>

### Required checks

- All CI checks pass. Which checks exist is stated in the [current state](ROADMAP.md#current-state).
- A review by a maintainer. Maintainers are the people with write access to this repository. If the author is a maintainer and there is no other maintainer, the author reviews and merges the pull request; otherwise, approval by a maintainer other than the author is required.
- Pull requests produced mainly by an AI agent are always reviewed by a human before merging.

<a id="repository-layout"></a>

### Repository layout

Kukw is laid out like any other target project, as [docs/formal-base.md](docs/formal-base.md) describes: its formal base, its requirements and specs, lives in a Lean package of its own in `formal/`, and its implementation and tests live in the Lake package at the root.
`formal/` is the default directory of the formal base, so the `kukw.config.toml` of this repository does not set `formalDir` (`PROJ_001`); it names the files of the implementation and the tests with `code` (`PROJ_002`).

| Path | Holds |
| --- | --- |
| `formal/Requirements/` | Kukw's own requirements, one module per requirement area, and the glossary (see [Writing a requirement](#writing-a-requirement)). |
| `formal/Specs/` | Kukw's own specs. Each module holds one Veil model, its properties, its model checks and the proofs of its properties, or the Lean definitions of one part of the system and the theorems about them ([docs/formal-base.md](docs/formal-base.md#specs)), and is named after what it models, not after a requirement area. |
| `Kukw/` | The implementation, which projects that depend on Kukw use. |
| `Main.lean` | The `kukw` executable, which runs the command of `Kukw/Cli.lean`. |
| `KukwTest/` | The tests in Lean. A module tests the module of `Kukw/` of the same name; `KukwTest/Axioms.lean` checks the axioms of the implementation and the tests, and imports every module of both. |
| `scripts/` | Scripts that CI runs, their tests, the tests that run the `kukw` command as a user runs it, such as `scripts/test-next-id.py`, and the tests that check the files of this repository, such as `scripts/test-toolchain.py`. A test file is named `test-*.py` or `*-test.py`, so that `scripts/run-tests.py` runs it with the others. It runs them in parallel processes, so a test file calls `unittest.main()` when it is run as a script, and its cases depend on no other case and write only to temporary directories of their own or of their class. |
| `kukw.config.toml` | The settings of Kukw for this repository: the files of the implementation and the tests, `Kukw/`, `KukwTest/` and `Main.lean` with `--`, and the scripts in `scripts/` with `#`, whose trace link comments `kukw check-links` checks. A new kind of file of the implementation or the tests is added to it. |
| `.kukw/` | Local working state and cache of Kukw. Ignored by git; nothing tracked is stored in it. |

- `formal/` is a Lake package that requires the root package with `path = ".."` and shares its dependencies. Build it with `lake build` in `formal/`. Its `lean-toolchain` and the revisions in its `lake-manifest.json` are the same as those of the root package: after changing them in the root package, run `lake update` in `formal/` too. `scripts/test-toolchain.py` checks this.
- A new module in `formal/Requirements/` or `formal/Specs/` is imported from the root module of its library, `formal/Requirements.lean` or `formal/Specs.lean`: `lake build` in `formal/` builds every module in these directories, but the `kukw` commands read only the modules that the root modules import.
- Every Lean file uses Lean's module system: it starts with `module`, marks what other modules use as `public`, and marks code that runs while elaborating as `meta`. A test that evaluates code with `#guard` or `run_cmd` also imports what it tests with `meta import`, in addition to the import it otherwise needs (`public import` for a file that uses the requirement commands). What both commands and the `kukw` command read, such as an environment extension, is not `meta`, and is kept in a module of its own, such as `Kukw/Requirement/Basic.lean`, which the module of the commands imports with `public meta import`, so that the commands also run in the modules that import it.
- The libraries of `formal/` import as [docs/formal-base.md](docs/formal-base.md#imports) describes. The root package does not depend on `formal/`: Kukw's implementation and tests link to it with trace links (see [Writing trace links](#writing-trace-links)), not by importing them.
- For the specs of this repository, `Kukw` is two things: the tool that gives them commands such as `formalizes`, as for every project, and the implementation that they model. A spec uses the commands only. It uses no type and no function of the implementation in a definition or a proposition, because the model would then follow the implementation: a spec that speaks of verification levels defines them itself. The import does not show such a use, so review checks it; only a link of such a declaration to a term is an error (`TRACE_006`).

<a id="writing-a-requirement"></a>

### Writing a requirement

Requirements are written as [docs/formal-base.md](docs/formal-base.md#requirements) describes. In this repository:

- Each requirement area has one module, `formal/Requirements/<Area>.lean`, named after the prefix of the area with only its first letter in upper case, such as `Req.lean` for `REQ`. It declares the area with `requirement_area` and then its requirements with `requirement`. A new area module is imported from `formal/Requirements.lean`. Requirement areas are independent of the `area:` labels on GitHub.
- `lake exe kukw next-id <AREA>`, run at the root of the repository after `lake build` in `formal/`, prints the ID of the next requirement of an area. A draft requirement has no ID and is referred to by the number of its Issue, such as `#123`.
- `lake exe kukw show-requirements <ID>...`, run at the root of the repository after `lake build` in `formal/`, shows requirements with their criteria, their links and the links that are missing, for review.
- A term is defined in the glossary, `formal/Requirements/Glossary.lean`, also when a single requirement uses it, as [docs/formal-base.md](docs/formal-base.md#glossary) describes. The words "requirement", "acceptance criterion", "ID" and "term" are terms too. They stand in most criteria, so a criterion refers to them only where the meaning matters, such as where a requirement and its ID are told apart. In plain words, they mean the same.
- Names of criteria are short, in `snake_case`, and say what the criterion is about, such as `prints_id`.
- During clarification, each criterion of Kukw's own requirements is decided at the strongest verification level that it can reach: `proved` when a spec can formalize it in Lean or in a Veil model and its proofs can be completed, `modelChecked` when a Veil model can formalize it and its properties can be model checked but not proved, `tested` when it cannot be formalized well, such as behavior at the boundary of the model, and `untested` only when it cannot be tested either. A weaker level is never decided because it is easier to reach.
- Write only what the requirement demands, and keep it short.
- When the ID of a requirement is withdrawn, the links to the requirement are removed in the same pull request, and its Issue is closed as described under [Status](#moving-information-from-a-to-b). Review checks that no withdrawal is removed, and that a requirement leaves its module only when its ID is withdrawn.
- The status of a requirement is kept in the labels of its Issue (see [above](#moving-information-from-a-to-b)), and artifacts link to the requirement (see [Writing trace links](#writing-trace-links)).

<a id="writing-trace-links"></a>

### Writing trace links

Specs and tests link to the individual acceptance criteria that they serve (`TRACE_001`, `TRACE_004`). The tests also name the claims of the specs that they check, and the implementation names the declarations of the specs that it follows ([docs/trace-links.md](docs/trace-links.md)).
Specs also link to each term of the glossary that they treat the one declaration that represents it. The criteria and the terms of the implementation are found from what it follows ([docs/trace-links.md](docs/trace-links.md#what-a-comment-names)).
A requirement does not link to its artifacts.

- **Specs** link the declarations that formalize an acceptance criterion with the `formalizes` command of `Kukw.TraceLink`, written after the declarations it names. It names a criterion or a term, never the requirement alone. Lean checks the criterion or the term, and the declarations, when `formal/` is built.
  - A property of a Veil model is linked inside the model. To a criterion at `modelChecked`, a `safety` or `invariant` property is linked by its name, so a model check is linked through the properties it checks. To a criterion at `proved`, a `temporal` property is linked with its formula, written from the criterion, after `#gen_theorems`, its proof and `prove_progress_by` ([docs/formal-base.md](docs/formal-base.md#temporal-propositions)):

    ```lean
    formalizes CORE_001.one_leader as □ ⌜ leader N ∧ leader M → N = M ⌝ with one_leader
    ```

  - A theorem proved by hand, such as one about the Lean definitions of a spec, is linked with the proposition that it proves, which Lean checks against the theorem, unfolding only reducible definitions and the functions that Lean makes for `match`: write the proposition as the theorem states it, not as it computes. One link names one theorem.

    ```lean
    formalizes CORE_001.semantic_version as ∀ v, isSemVer (render v) with render_isSemVer
    ```

  - The other declarations of a Veil model, such as its actions, are linked inside the model too, to a criterion at any level but `proved`, and a theorem to a criterion at any level but `modelChecked` ([docs/formal-base.md](docs/formal-base.md#verification-levels)). `kukw check-links` checks this (`TRACE_003`).
  - Nothing else is linked to a criterion. The one declaration that represents what a term names, of any kind but one that states a claim, is linked to the term, by its reference name, in the module that declares it (`TRACE_006`, [docs/formal-base.md](docs/formal-base.md#links-to-terms)):

    ```lean
    formalizes semantic_version with Version
    ```

- **Implementation** (`Kukw/`, `Main.lean`) and **tests** (`KukwTest/`, and the tests in `scripts/`) link with `kukw:` comments, as [docs/trace-links.md](docs/trace-links.md) describes: `--` in Lean and `#` in the Python tests in `scripts/`, as `kukw.config.toml` sets. This repository always writes the marker `kukw:` in lower case. A test that runs the `kukw` command as a user does names the theorems and properties whose claims it checks after `checks`, like any other test. `kukw check-links` checks the comments (`TRACE_005`), that the implementation follows a predicate, a function or an action that the propositions of every formalized criterion at `modelChecked` or `proved` write, and every declaration linked to a term (`TRACE_007`), and that every link covers code (`TRACE_008`). Review checks that a comment stands directly above what it links, as [docs/trace-links.md](docs/trace-links.md#placement) describes, that its range does not go on over code that is clearly not its own ([docs/trace-links.md](docs/trace-links.md#what-a-comment-covers)), that each `follows` fits ([docs/trace-links.md](docs/trace-links.md#code-and-definitions)), and that the tests that relate to a spec name its declarations.

<a id="rules-for-specs-and-proofs"></a>

### Rules for specs and proofs

- **Never weaken a spec to make a check pass.** If a counterexample, a failed proof or a failing test suggests that the requirement or the spec is wrong, go back to clarification. If the implementation is wrong, fix the implementation.
- **No `axiom`, and no `sorry` or `admit` in the implementation or the tests.** Assumptions, such as assumptions about the environment, are stated explicitly in the spec, so that they stay linked to the requirement. No declaration of `Kukw/` or `KukwTest/` depends on an axiom other than Lean's standard ones, except the declarations listed in `KukwTest/Axioms.lean`, which depend on `sorryAx` to test its check; `lake test` checks this. `Main.lean` only runs `Kukw.Cli.main`, and is not checked. `kukw check-axioms` checks `formal/` (`CHECK_001`).
- **A proof is checked by Lean.** A criterion reaches the verification level `proved` only when its proofs are complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`). The library `Specs` in `formal/` sets `veil.smt.trust` to `false` and `veil.violationIsError` to `true`; a spec does not change either option. A goal that Veil cannot reconstruct is proved by hand, or, in the proofs of a criterion below `proved`, left as `sorry`.
- **Proofs of a criterion to be proved are complete when they are linked.** A spec links to it only temporal properties of Veil models with their formulas, inside their models, and theorems with their propositions (`TRACE_001`, `TRACE_003`), and is merged with its complete proofs (`TRACE_002`). `kukw check-links` and `kukw check-axioms` check this.
- **Every criterion is verified at its decided level.** `kukw check-links` checks that a spec links to every criterion at `proved`, that a property of a Veil model is linked inside its model to every criterion at `modelChecked`, and that a test links to every criterion at `tested`. It also checks that the propositions of a criterion at `modelChecked` or `proved` use the declarations of the terms that the criterion refers to ([docs/formal-base.md](docs/formal-base.md#use-of-declarations)).
- **The implementation follows the types of the specs.** It has one type for each term that a type of the specs represents, and does not represent one concept several times. The type need not carry a proof, as a subtype does, and a representation chosen for efficiency, such as `NameSet`, may stay. Review checks this.
- **The implementation corresponds to the definitions of the specs.** A function that a spec has a counterpart for follows the definition or the action that it corresponds to, normally one to one ([docs/trace-links.md](docs/trace-links.md#code-and-definitions)). What makes the input of the specs or shows their results is stated by a criterion at `tested`.
- **Every formalized criterion and every declaration of a term is implemented.** `kukw check-links` fails while no implementation follows them, so a requirement, its specs and its implementation are merged together.
- Specs and tests link to the acceptance criteria that they serve, and implementations to the declarations of the specs that they follow (see [Writing trace links](#writing-trace-links)).

<a id="validating-a-requirement"></a>

### Validating a requirement

A requirement is validated, and goes back after a finding, as described in [docs/vision.md](docs/vision.md#validation).
This repository applies it as follows.

- **When.** A requirement is validated on `main`, once the pull request that gives it `stage: implemented` is merged and the judgment of the artifacts of each of its criteria counts (see [docs/vision.md](docs/vision.md#validation) and the [interim arrangements](ROADMAP.md#interim-arrangements)).
- **Who.** An agent or a contributor may run the checks and draft the record. The maintainer decides whether the requirement is accepted.
- **How.** Each acceptance criterion is checked by running Kukw as a user would: at the root of this repository, and in a throwaway project where a criterion needs a case that this repository does not have. Passing tests are a precondition of validation, not part of it: running them again does not check a criterion in the running system. The statement and the criteria are then checked against the intent of the requirement and against the decisions that its Issue lists under "Related decisions". If the Issue has no "Related decisions", they are added, and if they name records that were deleted or numbers from before the records were renumbered, they are changed to the current records; the criteria are checked against them before the requirement is validated.
- **Record.** A comment headed `## Validation` on the requirement Issue gives the commit of `main` that was validated, a table with what was observed for each criterion, and the verdict. It lists the observations that no criterion covers, each with the Issue that follows it up, or, for a case that the requirement Issue lists under "Cases left out" and whose reason the maintainer still accepts, with a reference to that entry. Each round of validation is a new comment.
- **Accepted.** The maintainer sets `stage: validated`, and closes the Issue when each criterion of the requirement has also reached its decided verification level (see [Status](#moving-information-from-a-to-b)).

A finding sends the requirement back as far as its cause, also after it was validated.

- A criterion that does not hold, found during validation or later, is reported as a bug Issue, which the pull request that fixes it closes.
- A requirement that the maintainer does not accept during validation is clarified again in its own Issue; the `## Validation` comment records the finding.
- Any other finding outside validation is reported as a bug Issue. Its "Suspected cause" is the reporter's guess, and its options name the rows of the table below; an observation that no criterion covers is reported as "Unknown" or "The requirement is wrong or incomplete".

The maintainer decides the cause, reopens the requirement Issue if it was closed, changes its "Related decisions" to the current records if they name deleted records or numbers from before the renumbering in #91 (see [Decisions](#decisions)), changes its `stage:` label, and comments there with the cause and the Issue or comment of the finding.

| Cause | Requirement Issue | Then |
| --- | --- | --- |
| "The requirement is wrong or incomplete". This includes a criterion that contradicts an accepted decision, behavior that the maintainer wants and no criterion states, and a requirement whose criteria all hold and that the maintainer does not accept. | Reopened if it was closed; `stage: clarified`. | It is clarified again in its Issue and changed under the same ID, unless clarification splits off a separate behavior as a new requirement Issue or withdraws the ID of the requirement (see [Writing a requirement](#writing-a-requirement)). |
| "The spec does not match the requirement". | Reopened if it was closed; `stage: clarified`. | The spec is changed, and model checking and proofs are repeated. |
| "The implementation does not match the requirement or the spec", or "The tests do not match the requirement or the spec", so that a criterion does not hold. | Reopened if it was closed; `stage: implemented`. | A pull request fixes them and closes the bug Issue. |
| "Unknown". | If a criterion does not hold: reopened if it was closed, and `stage: implemented`. Otherwise unchanged. | The cause is found in the bug Issue, and the requirement follows the row of that cause. |
| An observation that no criterion covers, that is not listed under "Cases left out", and that the maintainer does not want stated in the requirement. | Unchanged. | It is fixed as a bug, or becomes a new requirement Issue. |

- When the change to a requirement is agreed in its Issue, or its spec is found not to match it, one pull request makes the change and brings the requirement in `formal/Requirements/` and what the change makes stale in the specs, proofs, implementation and tests up to date. It refers to the requirement Issue with `Refs #123`, closes the bug Issue, if there is one, and sets the `stage:` label as for a new requirement.
- A requirement that went back to `stage: clarified` because it is wrong or incomplete is not ready for a spec or an implementation until its change is agreed in its Issue, as for a new requirement. When only its spec does not match it, the pull request that changes the spec can start at once.
- After any of these, the requirement is validated again.

<a id="coding-conventions"></a>

## Coding conventions

- Lean 4 code follows the naming conventions of the Lean 4 core library and Mathlib.
- The Lean toolchain in `lean-toolchain` matches the `lean-toolchain` of the pinned Veil revision, a tag or a commit and never a moving branch, and Lean and Veil are upgraded together, in one pull request. `scripts/test-toolchain.py` checks this after `lake build`, with the checkout of Veil in `.lake/packages/`. The names of the variables that Veil binds in a model, in `Kukw/VeilNames/Data.lean`, may change with it: `lake test` records them from the model in `KukwTest/VeilNames.lean`, fails when they differ, and prints the list to write there. When a new version of Veil adds a feature, that model uses it too, since a variable that only this feature binds is not found otherwise. `Kukw/VeilState.lean` reads the definitions that Veil makes, with the names `Theory`, `State` and `casesOn` and the classes `IsSubReaderOf` and `IsSubStateOf`, so it is looked at too. The other checks in `Kukw/VeilNames.lean` and `Kukw/VeilDeclarations.lean` make up for what Veil does without an error, such as reading a parameter as a component of the state of the same name, or leaving an action out of a model. When Veil changes this, a check that stays can reject a right model, so each of them is looked at again in the pull request that upgrades Veil. `hasProgram` in `Kukw/VeilDeclarations.lean` finds a `program` by the component `pc` and the type `pc_label` that Veil makes for it. When Veil adds another command that writes declarations of a model, `hasProgram` is extended to find it too.
- Public definitions have doc comments.
- Comments in source code, scripts and workflows explain the code. They do not refer to decision records or repeat what those records decide.

## Documentation conventions

- Documentation is written in Markdown.
- Diagrams in Markdown are written in [Mermaid](https://mermaid.js.org/) code blocks (`` ```mermaid ``), not as ASCII art or images, so that they can be reviewed as text and rendered by GitHub.
- Sections that other documents link to carry an explicit anchor (`<a id="..."></a>`), so that links survive changes to the heading text.
- Examples use clearly fictional Issue numbers, such as `#123`, rather than numbers of real Issues.

<a id="decisions"></a>

## Decisions

Decisions about the architecture, the formats or the tools of Kukw that choose one option among alternatives are recorded as Architecture Decision Records (ADRs) in [docs/decisions/](docs/decisions/), following [MADR 4.0](https://adr.github.io/madr/).
A change to the v1.0 goal is also recorded in a decision record.

A change to the rules in this file, in [AGENTS.md](AGENTS.md) or in the Issue and pull request templates does not need a decision record, unless it also makes a decision described above (for example, it changes the choice of an accepted record).
The change itself is the record, and the description of its pull request gives the reason.
When a decision record is required, the rules are updated in the same pull request.

A decision record holds one choice, and [docs/decisions/](docs/decisions/) holds only the records whose choices hold:

- A record decides one question among its considered options. It states the context, the decision drivers, the considered options, the chosen option with its reasons, and the consequences, at the level of the choice. A question with several parts is decided in several records.
- The rules that follow from the choice are stated where they apply: the behavior of Kukw in its requirements, the cases that clarification goes through in [docs/clarification.md](docs/clarification.md), the form of the formal base in [docs/formal-base.md](docs/formal-base.md), the trace links of the code of a project in [docs/trace-links.md](docs/trace-links.md), the Kukw cycle and validation in [docs/vision.md](docs/vision.md), the v1.0 goal in [ROADMAP.md](ROADMAP.md#v1-goal), and the development of this repository in this file. The record names the requirements, documents and sections that state them, and does not restate them. Such a rule changes without a new record, as long as the choice stays.
- When a choice changes, a new record decides it, and the same pull request deletes the record that it supersedes and updates the links to it from other records. The new record names the record it supersedes, by its number and title, in its context. A record is never replaced in part. A choice that is dropped without a replacement, such as a setting that Kukw removes, is dropped by deleting its record. A deleted record is read in the history of the repository. Once the pull request is merged, the open requirement Issues that list the deleted record under "Related decisions" are changed to list the new one; a closed requirement Issue is changed when it is reopened, before it is validated again (see [Validating a requirement](#validating-a-requirement)).
- The records were renumbered once, when they were rewritten in [#91](https://github.com/Double-oxygeN/kukw/issues/91). A record number in an Issue, a pull request or a commit before that change refers to the records as they were before it, which are read in the history of the repository, last on `main` at 9d4f10e.
- The other documents of this repository, the requirements, the specs and the code state their rules themselves, and neither link to decision records nor cite their numbers. Why a rule is as it is can be found from its history, through the pull request and the record that changed it.

Writing a record:

- Copy [the template](docs/decisions/adr-template.md) to `docs/decisions/NNNN-title-with-dashes.md`, numbered after the highest number that a record has had since the records were renumbered in #91, deleted records included (see the history of [docs/decisions/](docs/decisions/)). A number is never reused.
- Propose the record in a pull request with `status: proposed`. The status of a record is `proposed` or `accepted`; other statuses of MADR, such as `rejected` or `superseded by`, are not used.
- If the proposal is accepted, set `status: accepted` in the pull request; the record takes effect when the pull request is merged.
- If the proposal is rejected, close the pull request, or remove the record from it; the pull request keeps the reasoning.
- An accepted record is not changed in substance; its choice changes only by a new record, as above. Editorial changes, such as a fixed link, are allowed.
- A decision record describes the situation at the time it was made, so it may contain time-bound facts.
- A decision record decides about Kukw itself or for every target project, Kukw included. It contains nothing that only describes how this repository applies Kukw to itself, such as the names of its requirement areas, the contents of its `formal/` or its CI steps for them. Those are rules in this file, and the pull request that makes them gives the reasons.
- A choice that is to be reconsidered at a stated point is listed in the decisions to revisit in [ROADMAP.md](ROADMAP.md#revisit), and its record refers to that list.

## Versioning and releases

- Kukw uses [Semantic Versioning](https://semver.org/). See the [interim arrangements](ROADMAP.md#interim-arrangements) for any gaps in how breaking changes are made.
- Releases are tagged `vX.Y.Z` on `main` and published as GitHub Releases with release notes.
- A milestone is closed and released when its exit criteria are met (see [Planning](#planning)).
- `Kukw.version` in `Kukw/Version.lean` is what `kukw --version` prints. Between releases, it is the version of the next release followed by `-dev`, such as `0.2.0-dev`.

<a id="making-a-release"></a>

### Making a release

A maintainer releases version `X.Y.Z` as follows:

The two pull requests below that set the version need no Issue. Their description names the release, or the milestone that it closes.

1. Open a pull request that sets `Kukw.version` to `X.Y.Z`, titled `chore: release vX.Y.Z`, and merge it.
2. When CI has passed for the commit that squash-merging that pull request added to `main`, tag that commit and push the tag:

   ```sh
   git fetch origin
   git tag vX.Y.Z <commit>
   git push origin vX.Y.Z
   ```

3. The tag starts the [release workflow](.github/workflows/release.yml). It checks that the tagged commit is on `main` and that the tag matches the output of `kukw --version` (`scripts/check-release-tag.py`), and then creates the GitHub Release with notes generated from the pull requests merged since the previous release. The release holds the source only, without built binaries (see the [decisions to revisit](ROADMAP.md#revisit)). Edit the notes on GitHub if needed.
4. Open a pull request that sets `Kukw.version` to `A.B.C-dev`, where `A.B.C` is the version of the next release, titled `chore: start the development of vA.B.C`. When the release closes a milestone, the same pull request replaces the "Current milestone" section of [ROADMAP.md](ROADMAP.md#current-milestone) with the "Next milestone" section (see [Planning](#planning)), and when it is merged, the maintainer closes the GitHub Milestone of the released version. Before closing it, the maintainer copies the goal of the milestone from the version of [ROADMAP.md](ROADMAP.md) before that pull request into the description of the GitHub Milestone, in place of its link to the goal, so that the goal stays with its scope; a closed milestone no longer changes, so the copy cannot drift.

If the release workflow fails before it creates the release, delete the tag on GitHub and locally (`git push origin :refs/tags/vX.Y.Z`, `git tag -d vX.Y.Z`). The workflow runs as it is at the tagged commit, so tagging the same commit again runs it the same way. If the cause is in the repository, fix it in a pull request, and tag the commit that squash-merging that pull request added to `main` instead, as in step 2. If the cause is the tag itself, such as a tag on the wrong commit, tag the right commit.

## License

By contributing, you agree that your contributions are licensed under the [Apache License, Version 2.0](LICENSE).
