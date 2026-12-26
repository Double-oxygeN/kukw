# Kukw Roadmap

This file collects the time-bound information of the project: the goal for v1.0, the goal of the current milestone (and of the next milestone, from the time it is planned until it becomes the current milestone), the current state, interim arrangements that apply until a stated condition is met, and decisions to revisit at a stated point.
Other documents link to the sections below instead of repeating their content.

- How milestones are planned and changed is described in [CONTRIBUTING.md](CONTRIBUTING.md#planning).
- The scope of a milestone, the order of its work and its own exit criteria are in the description of its GitHub Milestone, not in this file. The exit criteria that every milestone has are in [CONTRIBUTING.md](CONTRIBUTING.md#planning).
- Themes and open questions are managed as GitHub Issues (see [CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)).

<a id="v1-goal"></a>

## Goal for v1.0

v1.0 is reached when all of the following are true:

1. At least one new feature of Kukw has gone through the full cycle **using Kukw itself**, up to a Lean proof:
   requirement → clarification → Veil spec → model checking → Lean proof → implementation → tests → validation.
2. Kukw provides agents that support the clarification of the requirements of a target project, and the clarification of Kukw's own requirements uses them.
3. Kukw checks, for every requirement of a target project, that its status is consistent, that every trace link resolves, and that each of its acceptance criteria has reached the verification level decided for it during clarification before the requirement counts as implemented, and the CI of this repository runs the check on Kukw's own requirements.
4. Kukw supports at least **two target languages**: Lean 4 and one language outside the Lean ecosystem.
5. Kukw can be introduced into an existing project without formalizing all of it.
6. A user guide covers installation, adoption into an existing project, and the full cycle.

Together, goals 1 to 3 mean that Kukw has reached bootstrapping level B3 (see [docs/vision.md](docs/vision.md#bootstrapping)); goals 2 and 3 are worded for every target project, so that they mean that level.
A change to this goal is recorded in a [decision record](docs/decisions/).

<a id="current-milestone"></a>

## Current milestone: v0.3 — Status of requirements

Reach bootstrapping level [B1](docs/vision.md#bootstrapping): Kukw reads the status of each requirement of a target project and reports it together with its trace links, and the development of Kukw uses the report.
This is the part of goal 3 of the [v1.0 goal](#v1-goal) that v0.2 leaves open: Kukw checks that the status of each requirement is consistent, and that each of its acceptance criteria has reached its decided verification level before the requirement counts as implemented.

Its scope, the order of its work and its exit criteria are in the description of the GitHub Milestone [v0.3](https://github.com/Double-oxygeN/kukw/milestone/4).

<a id="current-state"></a>

## Current state

| Item | Current value |
| --- | --- |
| Bootstrapping level | B0: the Kukw cycle is followed by hand. |
| CI checks | The [CI workflow](.github/workflows/ci.yml) builds the Lean package, runs `kukw --version`, runs the tests (`lake test`), which also check that no declaration of Kukw's implementation depends on an axiom other than Lean's standard ones, and that no declaration of the tests depends on such an axiom either, except `sorryAx` in the declarations that test its check, builds the formal base in `formal/` with Kukw's own requirements, whose IDs, areas, patterns of EARS of their acceptance criteria and references to the terms of the glossary are checked when they are built, and Kukw's own specs, whose model checks and proofs run when they are built, with the results of the SMT solver reconstructed as Lean proofs, and whose trace links to the acceptance criteria of the requirements and to the terms of the glossary are resolved when they are built, runs every test script in `scripts/` (`scripts/run-tests.py`). After the build, it runs `kukw check-axioms` at the root of the repository, which fails when a declaration of the formal base depends on an axiom other than Lean's standard ones and `sorryAx`, and when an acceptance criterion whose decided verification level is `proved` and that a spec links to has no complete proof, found from the linked theorems, and from the proofs of the linked temporal properties of Veil models and the verification conditions of their models, and it runs `kukw check-links` at the root of the repository, which fails when an acceptance criterion of Kukw's own requirements at `proved` has no `formalizes` that links to it, when one at `modelChecked` has no property of a Veil model linked to it inside its model, when a spec links to a criterion a declaration that its level does not allow, when a `kukw:` comment of the implementation and the tests that `kukw.config.toml` names has a wrong form, or names a requirement or a criterion that is not declared or that is withdrawn, or a spec declaration that is not in `formal/`, or after `checks` one that is neither a theorem nor a property, a temporal property or a trusted invariant of a Veil model, and when a criterion at `tested` has no test that links to it. Everything else is checked by review only. |
| Release flow | Releases are made as described in [Making a release](CONTRIBUTING.md#making-a-release). The [release workflow](.github/workflows/release.yml), started by pushing a tag `vX.Y.Z`, checks that the tagged commit is on `main` and that the tag matches the output of `kukw --version` (`scripts/check-release-tag.py`), and creates the GitHub Release with notes generated from the merged pull requests. |

<a id="interim-arrangements"></a>

## Interim arrangements

These arrangements fill gaps that exist only because Kukw is not finished yet.
Each one ends when its condition is met, and its entry is then removed.

| Arrangement | Ends when |
| --- | --- |
| **Breaking changes.** A minor version may contain breaking changes. Kukw itself is the only project that uses Kukw, so a breaking change moves Kukw's own formal base, code and tests in the same pull request, and considers no other project: Kukw's requirements state no error of their own for a form that Kukw no longer accepts, and Kukw provides nothing to move a project to the new form. | v1.0 is released. |
| **Reached verification levels.** Nothing records the verification level that each acceptance criterion of a requirement has reached. `stage: implemented` stands for every criterion having reached its decided level, which is checked when the label is set ([CONTRIBUTING.md](CONTRIBUTING.md#labels)); a requirement that goes back leaves that stage, and with it the levels that it claimed. | Kukw reports the verification level that each criterion has reached ([#94](https://github.com/Double-oxygeN/kukw/issues/94)). |
| **Links from the implementation.** Kukw does not read a criterion or a term after `implements` yet ([docs/trace-links.md](docs/trace-links.md#what-a-comment-names)): until it does, review finds the code that carries a term, and the implementation names the requirements that it implements, in place of the criteria or the terms, and the definitions, theorems or properties that it follows, also when they are linked to nothing. It reports none of these: a spec definition linked to a term that no implementation follows, a criterion that no implementation is linked to, a comment that names both a criterion and a term, and one that follows a declaration that is linked to nothing that it names. | Kukw reads the links of the implementation to criteria and terms ([#127](https://github.com/Double-oxygeN/kukw/issues/127)). |
| **Terms of Kukw's own requirements.** Not every term that Kukw's own requirements use is in the glossary yet. Until it is, a term that is not there is written out in each criterion that uses it, and review checks that the wordings agree. | The terms that Kukw's own requirements use are in the glossary ([#127](https://github.com/Double-oxygeN/kukw/issues/127)). |
| **Judgment of the artifacts.** Kukw has no command yet to judge the artifacts of an acceptance criterion and sign a record of it ([docs/vision.md](docs/vision.md#validation)). Until it has, the artifacts are judged in the review of the pull requests that make them, nothing records the judgment, and validation does not wait for a record. | Kukw records the judgment of the artifacts of each criterion ([#117](https://github.com/Double-oxygeN/kukw/issues/117)). |

<a id="revisit"></a>

## Decisions to revisit

These are current rules that are expected to be reconsidered at a certain point.
When the point is reached, the question is opened as an Issue, and any change is made as described in [CONTRIBUTING.md](CONTRIBUTING.md#decisions).

| Current rule | Revisit when |
| --- | --- |
| Requirement status is tracked with the `stage:` label of the requirement Issue ([CONTRIBUTING.md](CONTRIBUTING.md#moving-information-from-a-to-b)), and the result of validation is recorded in a comment on it ([CONTRIBUTING.md](CONTRIBUTING.md#validating-a-requirement)). | Kukw can track the status of its own requirements: consider moving status tracking into the repository. |
| Unclarified requirements, themes and open questions are managed as GitHub Issues ([CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)). | Kukw can manage its own requirements: consider moving them into the repository. |
| Decisions are recorded in MADR 4.0 format ([CONTRIBUTING.md](CONTRIBUTING.md#decisions)). | Kukw can track decisions itself: consider migrating the records into Kukw's own format. |
| Releases are published as source only, without built binaries ([CONTRIBUTING.md](CONTRIBUTING.md#making-a-release)). | The distribution of Kukw is planned, such as its installation for the user guide of the [v1.0 goal](#v1-goal): consider attaching built binaries. |
| The Lean toolchain follows the pinned Veil revision ([CONTRIBUTING.md](CONTRIBUTING.md#coding-conventions)). | Kukw's needs diverge from Veil's release cycle. |
| Kukw does not report the actions that a model check never enables; review checks them ([docs/formal-base.md](docs/formal-base.md#ears-and-veil)). | Veil offers the action coverage of a model check in its interface, such as in the result of a build or as an option that fails a model check: consider having Kukw check it. |
| Kukw does not record or repeat mutations of a Veil model; review checks that each criterion does not hold only because of a guard ([docs/formal-base.md](docs/formal-base.md#ears-and-veil)). | Veil supports mutations of a model: consider recording and repeating them with the spec. |
| Kukw checks the names of the variables and the components of a Veil model, and the state that its ghost relations are given ([docs/formal-base.md](docs/formal-base.md#temporal-propositions)). | Kukw takes a version of Veil in which a variable of a model cannot be taken for a component of its state, as [verse-lab/veil#192](https://github.com/verse-lab/veil/pull/192) proposes: consider removing the checks. |
| Kukw checks that no action of a Veil model is lost when a scope ends ([docs/formal-base.md](docs/formal-base.md#temporal-propositions)). | Veil keeps such an action or reports an error for it (see [verse-lab/veil#225](https://github.com/verse-lab/veil/issues/225)): consider removing the check. |
| Kukw's implementation and tests link to acceptance criteria, terms and spec declarations with `kukw:` line comments (`--` in Lean, `#` in the Python tests in `scripts/`), and links record the name of a criterion or a term, and the full names of the spec declarations they follow or check ([CONTRIBUTING.md](CONTRIBUTING.md#writing-trace-links)). | The final form of trace links in target-language code is decided ([#17](https://github.com/Double-oxygeN/kukw/issues/17)). |
| A project names the files of its implementation and its tests, each entry with its line comment, with the glob patterns of the setting `code` in `kukw.config.toml` (`PROJ_002`). | The final form of trace links in target-language code is decided ([#17](https://github.com/Double-oxygeN/kukw/issues/17)). |
