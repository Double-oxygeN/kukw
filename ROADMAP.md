# Kukw Roadmap

This file collects the time-bound information of the project: the goal for v1.0, the current milestone, interim arrangements that apply until a stated condition is met, and decisions to revisit at a stated point.
Other documents refer to the sections below instead of repeating their content.

- How milestones are planned and changed is described in [CONTRIBUTING.md](CONTRIBUTING.md#planning).
- Themes (planned work beyond the current milestone) and open questions are managed as GitHub Issues (see [CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)).

<a id="v1-goal"></a>

## Goal for v1.0

v1.0 is reached when all of the following are true:

1. At least one new feature of Kukw has gone through the full cycle **using Kukw itself**:
   requirement → clarification → Veil spec → model checking → Lean proof → implementation → tests → validation.
2. CI checks that every requirement in this repository is in a consistent state, and that every trace link resolves.
3. Kukw supports at least **two target languages**: Lean 4 and one language outside the Lean ecosystem.
4. Kukw can be introduced into an existing project without formalizing all of it.
5. A user guide covers installation, adoption into an existing project, and the full cycle.

At v1.0, Kukw has reached bootstrapping level B3 (see [docs/vision.md](docs/vision.md#bootstrapping)).
A change to this goal is recorded as a [decision](docs/decisions/).

<a id="current-milestone"></a>

## Current milestone: v0.1 — Walking skeleton

Set up the project and take one small requirement through the whole cycle by hand (bootstrapping level B0).

- Lean 4 project scaffold: Lake package, Veil dependency, toolchain aligned with Veil ([decision 0001](docs/decisions/0001-align-lean-toolchain-with-veil.md)).
- CI on GitHub Actions: build, tests, the toolchain check, and a check that no untracked `sorry` exists.
- First version of the **requirement format** for clarified requirements: stable IDs, a tracked location in the repository, fields for trace links, and a reference to the Issue the requirement came from.
- Directory layout for requirements, specs, proofs, implementation and tests, and the role of `.kukw/`.
- One requirement of Kukw itself taken through every stage by hand, with all trace links written down.
- A `kukw` executable with a minimal command (for example `kukw --version`) to establish the release flow.

Exit criteria: the first requirement is traced end to end, and CI is green.

<a id="interim-arrangements"></a>

## Interim arrangements

These arrangements fill gaps that exist only because Kukw is not finished yet.
Each one ends when its condition is met. The documents that depend on it link here.

| Arrangement | Ends when |
| --- | --- |
| <a id="interim-bootstrapping-level"></a>**Bootstrapping level.** The project is at level B0: the Kukw cycle is followed by hand. | Kukw reports the status and trace links of its own requirements (B1). |
| <a id="interim-requirement-format"></a>**Requirement format.** No in-repository format for clarified requirements exists yet. Clarified requirements stay in their Issue, labeled `stage: clarified`, and are referred to by Issue number (for example `#12`). | The requirement format is defined in v0.1. Existing clarified requirements are then moved into the repository. |
| <a id="interim-no-build"></a>**No Lean project yet.** There is no build, test or CI. Changes are checked by review only. | The Lean project scaffold and CI of v0.1 are merged. |

<a id="revisit"></a>

## Decisions to revisit

These are current rules, described in the stable documents, that are expected to be reconsidered at a certain point.
When the point is reached, the question is opened as an Issue, and any change is made to the stable documents and recorded as a [decision](docs/decisions/).

| Current rule | Revisit when |
| --- | --- |
| Requirement status is tracked with the `stage:` and `formal:` labels of the requirement Issue ([CONTRIBUTING.md](CONTRIBUTING.md#moving-information-from-a-to-b)). | Kukw can track the status of its own requirements: consider moving status tracking into the repository. |
| Unclarified requirements, themes and open questions are managed as GitHub Issues ([CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)). | Kukw can manage its own requirements: consider moving them into the repository. |
