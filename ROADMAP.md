# Kukw Roadmap

This file collects the time-bound information of the project: the goal for v1.0, the current milestone (and the next milestone, from the time it is planned until it becomes the current milestone), the current state, interim arrangements that apply until a stated condition is met, and decisions to revisit at a stated point.
Other documents link to the sections below instead of repeating their content.

- How milestones are planned and changed is described in [CONTRIBUTING.md](CONTRIBUTING.md#planning).
- Themes and open questions are managed as GitHub Issues (see [CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)).

<a id="v1-goal"></a>

## Goal for v1.0

v1.0 is reached when all of the following are true:

1. At least one new feature of Kukw has gone through the full cycle **using Kukw itself**, up to a Lean proof:
   requirement → clarification → Veil spec → model checking → Lean proof → implementation → tests → validation.
2. Kukw provides agents that support the clarification of the requirements of a target project, and the clarification of Kukw's own requirements uses them.
3. Kukw checks, for every requirement of a target project, that its status is consistent, that every trace link resolves, and that it has reached the formal level decided during clarification before it counts as implemented, and the CI of this repository runs the check on Kukw's own requirements.
4. Kukw supports at least **two target languages**: Lean 4 and one language outside the Lean ecosystem.
5. Kukw can be introduced into an existing project without formalizing all of it.
6. A user guide covers installation, adoption into an existing project, and the full cycle.

Together, goals 1 to 3 mean that Kukw has reached bootstrapping level B3 (see [docs/vision.md](docs/vision.md#bootstrapping)); goals 2 and 3 are worded for every target project as decided in [decision 0008](docs/decisions/0008-word-the-v1-goal-for-every-target-project.md).
A change to this goal is recorded in a [decision record](docs/decisions/).

<a id="current-milestone"></a>

## Current milestone: v0.2 — Precise trace links

Make the trace links of a requirement precise and checked by Kukw, and write down how a requirement is validated, from what was learned by taking the first requirements of Kukw through the cycle by hand in v0.1.
The Issues of this milestone are assigned to the GitHub Milestone [v0.2](https://github.com/Double-oxygeN/kukw/milestone/3).

- **Links to acceptance criteria.** Each acceptance criterion of a requirement can be referenced, and specs and tests link to individual criteria. Kukw finds the proofs of a requirement to be proved from the properties linked to it, and reports the criteria that nothing links to.
- **Links to spec declarations.** The implementation and the tests link to the spec declarations they follow and check, in addition to the requirement. Its form is decided together with the links to criteria, so that the form of trace links changes only once.
- **Report of links to requirements that are not declared.** Kukw reports every `kukw:` comment in the implementation and the tests of a target project that names a requirement that is not declared or that is withdrawn, in the new form of trace links. It also resolves the names of spec declarations in these comments, as decided in [decision 0010](docs/decisions/0010-link-implementation-and-tests-to-spec-declarations.md); whether it also resolves the references to criteria is decided in the clarification of these requirements.
- **Validation.** The cycle describes how a requirement is validated and how it goes back after failed validation, and `CONTRIBUTING.md` applies it to this repository. The bugs found while validating the requirements of v0.1 are then handled as it describes.
- **Directory of the formal base.** Kukw reads the directory of the formal base, its requirements and specs, from `kukw.config.toml`, with `formal/` as the default, and `kukw check-axioms` checks the formal base when it is run at the root of a project, as `kukw next-id` does.

Each of these that changes the behavior of Kukw is a requirement of Kukw and goes through the cycle, up to the formal level decided during clarification, and each decision among alternatives is recorded in a decision record.
v0.2 does not reach bootstrapping level B1: Kukw reports links to requirements that are not declared, but not yet the status of requirements.

Exit criteria: every Issue of the GitHub Milestone v0.2 is closed, and every requirement of the milestone is validated and has reached its decided formal level; the features of the milestone are used on Kukw's own requirements and in the CI of this repository: Kukw's own specs, implementation and tests use the new trace links, the CI runs the report of links to requirements on Kukw's implementation and tests, and it runs `kukw check-axioms` at the root of the repository; CI is green.

<a id="current-state"></a>

## Current state

| Item | Current value |
| --- | --- |
| Bootstrapping level | B0: the Kukw cycle is followed by hand. |
| CI checks | The [CI workflow](.github/workflows/ci.yml) builds the Lean package, runs `kukw --version`, runs the tests (`lake test`), builds the formal base in `formal/` ([decision 0003](docs/decisions/0003-keep-requirements-and-specs-in-a-formal-package.md)) with Kukw's own requirements, whose IDs and areas are checked when they are built ([decision 0002](docs/decisions/0002-write-requirements-as-lean-declarations.md)), and Kukw's own specs, whose model checks and proofs run when they are built, with the results of the SMT solver reconstructed as Lean proofs, and whose trace links to the acceptance criteria of the requirements are resolved when they are built ([decision 0004](docs/decisions/0004-link-specs-with-a-command-and-lean-code-with-comments.md)), runs every test of the scripts in one run (`scripts/run-tests.py`): the tests of the check of release tags and of the check of `sorry`, `admit` and `axiom`, and the tests of `kukw next-id` (`scripts/test-next-id.py`) and of `kukw check-links` (`scripts/test-check-links.py`), which run them at the root of fictional projects in temporary directories, with a formal base in `formal/`, and check, for `kukw next-id`, that it fails when it is not run at the root of a project, that it fails before the formal base is built and builds nothing, that it prints one ID for a declared area and fails for an undeclared one or one that the root module does not import, and that it reads the requirements as last built, and the tests of the directory of the formal base that `kukw.config.toml` sets (`scripts/test-formal-dir.py`), which run both commands with a formal base in `spec/formal/` and check the errors and warnings of the file, checks that `lean-toolchain` matches the pinned Veil revision ([decision 0001](docs/decisions/0001-align-lean-toolchain-with-veil.md)) and that the toolchain and the dependency revisions of `formal/` match those of the root package, and checks that every `sorry`, `admit` and `sorryAx` has a `TODO(#123)` comment and that there is no `axiom` ([rules for specs and proofs](CONTRIBUTING.md#rules-for-specs-and-proofs)). Whether the referenced Issues are open is checked in review: the check lists every tracked occurrence with its Issues in its job summary. After the build, it runs `kukw check-axioms` on the root package with its tests and on `formal/`, which fails when a declaration depends on an axiom other than Lean's standard ones and `sorryAx`, and when a requirement whose decided formal level is "proved" and that a spec links to has no complete proof, found from the linked theorems and from the verification conditions of the linked properties of Veil models ([decision 0005](docs/decisions/0005-check-the-axioms-of-proofs-by-the-decided-formal-level.md), [decision 0009](docs/decisions/0009-link-specs-and-tests-to-named-acceptance-criteria.md)), and it runs `kukw check-links` at the root of the repository, which fails when an acceptance criterion of Kukw's own requirements marked `formalized` has no `formalizes` that links to it. Whether every criterion marked `tested` has a test that links to it is checked in review, and so is whether the spec declarations that the `kukw:` comments of the implementation and the tests name after `follows` and `checks` exist in `formal/`, and whether those after `checks` are theorems or properties. A `sorry` that a tactic or a command adds in the proofs of a requirement below "proved", such as a goal that Veil trusts to the SMT solver, is checked in review. Everything else is checked by review only. |
| Release flow | Releases are made as described in [Making a release](CONTRIBUTING.md#making-a-release). The [release workflow](.github/workflows/release.yml), started by pushing a tag `vX.Y.Z`, checks that the tagged commit is on `main` and that the tag matches the output of `kukw --version` (`scripts/check-release-tag.py`), and creates the GitHub Release with notes generated from the merged pull requests. |

<a id="interim-arrangements"></a>

## Interim arrangements

These arrangements fill gaps that exist only because Kukw is not finished yet.
Each one ends when its condition is met, and its entry is then removed.

There are no interim arrangements at the moment.

<a id="revisit"></a>

## Decisions to revisit

These are current rules that are expected to be reconsidered at a certain point.
When the point is reached, the question is opened as an Issue, and any change is made as described in [CONTRIBUTING.md](CONTRIBUTING.md#decisions).

| Current rule | Revisit when |
| --- | --- |
| Requirement status is tracked with the `stage:` and `formal:` labels of the requirement Issue ([CONTRIBUTING.md](CONTRIBUTING.md#moving-information-from-a-to-b)), and the result of validation is recorded in a comment on it ([CONTRIBUTING.md](CONTRIBUTING.md#validating-a-requirement)). | Kukw can track the status of its own requirements: consider moving status tracking into the repository. |
| Unclarified requirements, themes and open questions are managed as GitHub Issues ([CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)). | Kukw can manage its own requirements: consider moving them into the repository. |
| Decisions are recorded in MADR 4.0 format ([decision 0000](docs/decisions/0000-use-markdown-architectural-decision-records.md)). | Kukw can track decisions itself: consider migrating the records into Kukw's own format. |
| Releases are published as source only, without built binaries ([CONTRIBUTING.md](CONTRIBUTING.md#making-a-release)). | The distribution of Kukw is planned, such as its installation for the user guide of the [v1.0 goal](#v1-goal): consider attaching built binaries. |
| The Lean toolchain follows the pinned Veil revision ([decision 0001](docs/decisions/0001-align-lean-toolchain-with-veil.md)). | Kukw's needs diverge from Veil's release cycle. |
| Kukw's implementation and tests link to requirements, acceptance criteria and spec declarations with `kukw:` line comments (`--` in Lean, `#` in the Python tests in `scripts/`), and links record the ID of a requirement or the name of a criterion, and the full names of the spec declarations they follow or check ([decision 0004](docs/decisions/0004-link-specs-with-a-command-and-lean-code-with-comments.md), [decision 0009](docs/decisions/0009-link-specs-and-tests-to-named-acceptance-criteria.md), [decision 0010](docs/decisions/0010-link-implementation-and-tests-to-spec-declarations.md)). | The final form of trace links in target-language code is decided ([#17](https://github.com/Double-oxygeN/kukw/issues/17)). |
