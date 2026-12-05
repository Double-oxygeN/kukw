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
| A: Fluid | Unclarified requirements, themes, open questions, bugs, tasks, and their status | GitHub: Issues, sub-issues, labels, milestones |
| B: Stable | Vision, rules, decisions, clarified requirements, specs, proofs | This repository: [docs/vision.md](docs/vision.md), this file, [AGENTS.md](AGENTS.md), [docs/decisions/](docs/decisions/), templates, and the requirement and spec files |
| C: Time-bound | The v1.0 goal, the current milestone, interim arrangements | [ROADMAP.md](ROADMAP.md) only |

Rules:

- Category B documents do not contain time-bound statements (such as "until v0.1" or "once X exists"). They link to the relevant section of [ROADMAP.md](ROADMAP.md) instead.
- Category C information is written only in [ROADMAP.md](ROADMAP.md).
  When an interim arrangement ends, its entry is removed, and the stable documents need no change.
  When a decision to revisit is reconsidered, any resulting change to the stable documents is made like any other rule change.
- Category A information is not copied into the repository. Documents only say where on GitHub to find it.

<a id="moving-information-from-a-to-b"></a>

### Moving information from A to B

Information moves into the repository when its ambiguity is resolved:

```mermaid
flowchart LR
    subgraph A["A: GitHub"]
        issue["Requirement Issue"]
        q["Open question Issue"]
    end
    subgraph B["B: Repository"]
        req["Clarified requirement<br/>(+ spec, proof)"]
        dr["Decision record"]
    end
    issue -- "clarified" --> req
    q -- "decided" --> dr
```

- **Requirements.** When a requirement reaches `stage: clarified`, its content moves into the repository, whether or not it will be formalized. The requirement file refers to the Issue it came from. From then on, the repository is the source of truth for the content. See [interim arrangements](ROADMAP.md#interim-requirement-format) for how this works before the requirement format exists.
- **Status.** The status of a requirement is tracked with the `stage:` and `formal:` labels of its Issue, also after its content has moved into the repository. The Issue stays open until the requirement reaches its final stage.
- **Open questions.** When an open question is decided, the decision is recorded in [docs/decisions/](docs/decisions/) and the Issue is closed with a link to the record.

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

- **v1.0 goal.** Defined in [ROADMAP.md](ROADMAP.md#v1-goal). A change to it is recorded as a decision.
- **Current milestone.** Exactly one milestone is planned in detail at a time. It has a version number, a scope and exit criteria. It is described in [ROADMAP.md](ROADMAP.md#current-milestone) and exists as a GitHub Milestone.
- **Themes.** All other planned work is grouped into themes. A theme is an Issue labeled `type: theme`, and the work that belongs to it is attached as sub-issues. Themes have no version number and no fixed order, and they may be added, split, merged or closed at any time.
- **Planning the next milestone.** When the current milestone is about to be completed, the next one is planned: its scope is taken from one or more themes based on feedback from the current one, and it gets the next version number. The plan is proposed in a pull request that updates [ROADMAP.md](ROADMAP.md), and a GitHub Milestone is created for it.
- **The whole cycle from the start.** Every milestone leaves the whole Kukw cycle runnable, even if some stages are done by hand. Milestones automate or deepen stages; they do not add stages one after another.
- **Dogfooding gate.** A milestone is done only when its features have been used on Kukw's own requirements.

## Workflow overview

Kukw is developed with its own cycle (see [docs/vision.md](docs/vision.md#the-kukw-cycle)).
How much of it is supported by Kukw itself depends on the current [bootstrapping level](ROADMAP.md#interim-bootstrapping-level).

1. **Open an Issue.** New behavior starts as a requirement Issue. Defects are bug Issues. Other work is a task Issue.
2. **Clarify.** Discuss open points in the Issue until the requirement is clear. Then move it into the repository (see [above](#moving-information-from-a-to-b)).
3. **Work in a branch** and open a pull request that links the Issue.
4. **Review and merge.** A maintainer review and passing checks are required.

Small fixes (typos, broken links) may skip the Issue.

## Issues

### Types

| Type | Use for | Template |
| --- | --- | --- |
| Requirement | New or changed behavior of Kukw | `Requirement` |
| Bug | Behavior that differs from a requirement or spec | `Bug report` |
| Task | Infrastructure, refactoring, documentation, research | `Task` |
| Theme | A group of related work beyond the current milestone | `Theme` |

An open question is an Issue of any type labeled `needs: decision`.

### Labels

| Group | Meaning |
| --- | --- |
| `type:` | Kind of Issue. Exactly one per Issue. |
| `stage:` | How far a requirement has progressed toward delivery: `draft`, `clarified`, `implemented`, `validated`. Only on requirement Issues. Exactly one. |
| `formal:` | The strongest formal guarantee a requirement has reached: `specified`, `model-checked`, `proved`. Only on requirement Issues. At most one; no label means "not formalized". |
| `area:` | Part of the project affected. The list of areas is maintained on GitHub. |
| `needs:`, `blocked` | What is needed to move on. |

Delivery progress and formal guarantees are tracked separately, because a requirement does not have to be formalized to be implemented.
How far a requirement should be formalized is decided during clarification.
For example, a requirement labeled `stage: implemented` and `formal: model-checked` is implemented, and its spec has passed model checking but has not been proved.

### Milestones

Only the current milestone and `v1.0` exist as GitHub Milestones.

- Issues planned for the current milestone are assigned to it.
- Issues that are required for the v1.0 goal but not yet scheduled are assigned to `v1.0`.
- All other Issues have no milestone. They are attached to a theme as sub-issues.

<a id="branches"></a>

## Branches

- `main` is always releasable. Nobody pushes to it directly. All changes are merged through pull requests.
- Topic branches are named `<type>/<issue-number>-<short-description>`, for example `feat/12-requirement-format`.
  Use the same `<type>` values as commit messages (see below).

## Commits

Commit messages follow [Conventional Commits](https://www.conventionalcommits.org/):

```text
<type>(<optional scope>): <summary in imperative mood>

<optional body: what and why>

<optional footer: Refs #12, BREAKING CHANGE: ...>
```

| Type | Use for |
| --- | --- |
| `feat` | New behavior |
| `fix` | Bug fix |
| `spec` | Requirements, Veil specs, properties |
| `proof` | Lean proofs |
| `test` | Tests |
| `docs` | Documentation |
| `refactor` | Code changes without behavior changes |
| `build` | Build system, dependencies, toolchain |
| `ci` | CI configuration |
| `chore` | Other maintenance |

Commits written with an AI agent carry a `Co-Authored-By:` trailer for the agent.

## Pull requests

- One pull request addresses one Issue, or one coherent part of it.
- The title follows the commit message format. Pull requests are squash-merged, and the title becomes the commit message on `main`.
- Link the Issue (`Closes #12` or `Refs #12`).
- Fill in the pull request template, including the traceability section.
- Update the `stage:` and `formal:` labels of the requirement Issue when the pull request moves it forward.

<a id="required-checks"></a>

### Required checks

- All CI checks pass. Which checks exist at the moment is described in the [interim arrangements](ROADMAP.md#interim-arrangements) and in the CI configuration.
- A review by a maintainer. If the author is a maintainer and there is no other maintainer, the author reviews and merges the pull request; otherwise, approval by a maintainer other than the author is required.
- Pull requests produced mainly by an AI agent are always reviewed by a human before merging.

### Rules for specs and proofs

- **Never weaken a spec to make a check pass.** If a counterexample or a failed proof suggests that the spec is wrong, go back to clarification.
- No `sorry`, `admit` or new `axiom` on `main`, unless it is listed in a tracking Issue and marked in the code with a comment that references that Issue.
- Specs, proofs, implementations and tests reference the ID of the requirement they serve. See the [interim arrangements](ROADMAP.md#interim-requirement-format) for the current ID scheme.

## Coding conventions

- Lean 4 code follows the naming conventions of the Lean 4 core library and Mathlib.
- The Lean toolchain in `lean-toolchain` matches the pinned Veil revision. See [decision 0001](docs/decisions/0001-align-lean-toolchain-with-veil.md).
- Public definitions have doc comments.

## Documentation conventions

- Documentation is written in Markdown.
- Diagrams in Markdown are written in [Mermaid](https://mermaid.js.org/) code blocks (`` ```mermaid ``), not as ASCII art or images, so that they can be reviewed as text and rendered by GitHub.
- Sections that other documents link to carry an explicit anchor (`<a id="..."></a>`), so that links survive changes to the heading text.

## Decisions

Decisions that affect the architecture, the process, or the formats used by Kukw are recorded as Architecture Decision Records (ADRs) in [docs/decisions/](docs/decisions/), following [MADR 4.0](https://adr.github.io/madr/) (see [decision 0000](docs/decisions/0000-use-markdown-architectural-decision-records.md)).

- Copy [the template](docs/decisions/adr-template.md) to `docs/decisions/NNNN-title-with-dashes.md`, using the next free number.
- Propose the record in a pull request with `status: proposed`, and set it to `accepted` before merging.
- An accepted record is not changed in substance. A new record supersedes it, and the old record's status is set to `superseded by ADR-NNNN`.
- A decision record describes the situation at the time it was made, so it may contain time-bound facts.

## Versioning and releases

- Kukw uses [Semantic Versioning](https://semver.org/). Before v1.0, minor versions may contain breaking changes.
- Releases are tagged `vX.Y.Z` on `main` and published as GitHub Releases with release notes.
- A milestone is closed and released when its exit criteria in [ROADMAP.md](ROADMAP.md#current-milestone) are met.

## License

By contributing, you agree that your contributions are licensed under the [Apache License, Version 2.0](LICENSE).
