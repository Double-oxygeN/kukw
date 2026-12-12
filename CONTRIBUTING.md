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
| A: Fluid | Unclarified requirements, themes, open questions, bugs, tasks, and their status; decisions that are not recorded in a decision record (see [Moving information from A to B](#moving-information-from-a-to-b)) | GitHub: Issues, sub-issues, labels, milestones, pull request descriptions |
| B: Stable | Vision, rules, decision records, clarified requirements, specs, proofs | This repository: [docs/vision.md](docs/vision.md), this file, [AGENTS.md](AGENTS.md), [docs/decisions/](docs/decisions/), templates, and the requirement and spec files |
| C: Time-bound | The v1.0 goal, the current milestone, the current state, interim arrangements, decisions to revisit | [ROADMAP.md](ROADMAP.md) only |

Rules:

- Category B documents do not contain time-bound statements (such as "until v0.1" or "once X exists"). They link to the relevant section of [ROADMAP.md](ROADMAP.md) instead.
- Category C information is written only in [ROADMAP.md](ROADMAP.md).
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

- **Requirements.** When a requirement reaches `stage: clarified`, its content moves into the repository, whether or not it will be formalized (see [Writing a requirement](#writing-a-requirement)). The pull request that adds the requirement links the Issue it was clarified from, and the requirement records the formal level decided during clarification. From then on, the repository is the source of truth for the content. See the [interim arrangements](ROADMAP.md#interim-arrangements) for any gaps in this process.
- **Status.** The status of a requirement is tracked with the `stage:` and `formal:` labels of its Issue, also after its content has moved into the repository. A maintainer closes the Issue by hand when the requirement has `stage: validated` and has reached its decided formal level, and reopens it when a finding sends the requirement back (see [Validating a requirement](#validating-a-requirement)). When a requirement is withdrawn (see [Writing a requirement](#writing-a-requirement)), a maintainer closes its Issue with the `wontfix` label and a comment that links to the pull request that withdraws it.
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
- **Current milestone.** The milestone being worked on is planned in detail. It has a version number, a scope and exit criteria. It is described in [ROADMAP.md](ROADMAP.md#current-milestone) and exists as a GitHub Milestone.
- **Themes.** Planned work is grouped into themes. A theme is an Issue labeled `type: theme`, and the work that belongs to it is attached as sub-issues. Themes have no milestone, no version number and no fixed order, and they may be added, split, merged or closed at any time. Sub-issues of a theme are scheduled individually (see [Milestones](#milestones)).
- **Planning the next milestone.** When the current milestone is about to be completed, the next one is planned: its scope is taken from one or more themes based on feedback from the current one, and it gets the next version number. A GitHub Milestone is created for it, and the plan is proposed in a pull request that adds a "Next milestone" section to [ROADMAP.md](ROADMAP.md), next to the current milestone. When the current milestone is closed and released, the "Next milestone" section replaces the "Current milestone" section.
- **The whole cycle from the start.** Every milestone leaves the whole Kukw cycle runnable, even if some steps are done by hand. Milestones automate or deepen steps; they do not add steps one after another.
- **Dogfooding gate.** A milestone is done only when its features exist for every target project and have been used on Kukw's own requirements.

## Workflow overview

Kukw is developed with its own cycle (see [docs/vision.md](docs/vision.md#the-kukw-cycle)).
How much of it is supported by Kukw itself depends on the bootstrapping level stated in the [current state](ROADMAP.md#current-state).

1. **Open an Issue.** New behavior starts as a requirement Issue. Wrong or unexpected behavior is a bug Issue. Other work is a task Issue.
2. **Clarify.** Discuss open points in the Issue until the requirement is clear, and check its acceptance criteria against the accepted decisions it touches, which the Issue lists under "Related decisions". Then move it into the repository (see [above](#moving-information-from-a-to-b)).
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

### Labels

| Group | Meaning |
| --- | --- |
| `type:` | Kind of Issue. Exactly one per Issue. |
| `stage:` | How far a requirement has progressed toward delivery: `draft`, `clarified`, `implemented`, `validated`. Only on requirement Issues. Exactly one. `implemented` is set only when implementation and tests exist and the requirement has reached its decided formal level. A requirement goes back to an earlier stage as described in [Validating a requirement](#validating-a-requirement). |
| `formal:` | The formal level a requirement has reached: `specified`, `model-checked`, `proved`. Only on requirement Issues. At most one; no label means the formal level is "none". |
| `scope:` | Whether an Issue is about Kukw as a product (`scope: product`) or about how this repository is developed (`scope: repository`). Exactly one per Issue. See [Scope](#scope). |
| `area:` | Part of the project affected. The list of areas is maintained on GitHub. |
| `needs:`, `blocked` | What is needed to move on. |
| `duplicate`, `invalid`, `wontfix` | Why an Issue was closed without being done. |
| `good first issue`, `help wanted` | Issues suited for new contributors, or where help is welcome. |

Delivery progress and formal level are tracked separately, because a requirement does not have to be formalized to be implemented.
How far a requirement should be formalized is decided during clarification.
For example, a requirement whose decided formal level is "model-checked" and that is labeled `stage: implemented` and `formal: model-checked` has a spec that passed model checking, and it is implemented without a proof.

<a id="scope"></a>

### Scope

Kukw is developed with Kukw, so work on Kukw as a product and work on this repository are often mixed. The `scope:` label keeps a product question from being solved only for this repository.

- `scope: product`: Kukw as every [target project](docs/vision.md#terminology) uses it, Kukw itself included. For example: its behavior, the cycle and the formats and rules it reads or enforces, its code and its user documentation.
- `scope: repository`: how this repository is developed. For example: the rules in this file, the Issue and pull request templates, the labels and milestones on GitHub, the CI workflows and scripts that check only this repository, and releases.

The examples do not decide by file: a change to [docs/vision.md](docs/vision.md), [ROADMAP.md](ROADMAP.md) or a decision record can be either. To choose, ask: does it change what Kukw does or decides for a target project, or would a target project other than Kukw need Kukw to provide it too? If so, it is `scope: product`, even when the need comes from Kukw's own development. For example, a check that every trace link names a declared requirement is something every target project needs from Kukw, so it is product work, although Kukw's own links are the first to be checked. A check of the release tag of this repository is not, although other projects make releases too.

- Each Issue has exactly one `scope:` label. The requirement template sets it; for other Issues, the author adds it, or a maintainer when triaging the Issue. If any part of an Issue is product work, the Issue is `scope: product`, and the work in this repository that follows from it, such as moving Kukw's own trace links to a new form or running a new check in CI, belongs to the same Issue.
- New or changed behavior of Kukw is a requirement Issue and goes through the cycle, also when it comes up in a task, and a decision that falls under [Decisions](#decisions) is recorded in a decision record. Requirement Issues are always `scope: product`.
- A `scope: repository` Issue does not change the behavior of Kukw. If work on this repository needs something that a target project other than Kukw would need Kukw to provide too, open a `scope: product` Issue for it instead of solving it only here, for example in a script in `scripts/`.

<a id="milestones"></a>

### Milestones

The open GitHub Milestones are the current milestone, `v1.0`, and the next milestone from the time it is planned until it becomes the current milestone.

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
- Update the `stage:` and `formal:` labels of the requirement Issue when the pull request moves it forward, or brings a requirement that went back up to date (see [Validating a requirement](#validating-a-requirement)).

<a id="required-checks"></a>

### Required checks

- All CI checks pass. Which checks exist is stated in the [current state](ROADMAP.md#current-state).
- A review by a maintainer. Maintainers are the people with write access to this repository. If the author is a maintainer and there is no other maintainer, the author reviews and merges the pull request; otherwise, approval by a maintainer other than the author is required.
- Pull requests produced mainly by an AI agent are always reviewed by a human before merging.

<a id="repository-layout"></a>

### Repository layout

Kukw is laid out like any other target project, as decided in [decision 0003](docs/decisions/0003-keep-requirements-and-specs-in-a-formal-package.md): its formal base, its requirements and specs, lives in a Lean package of its own in `formal/`, and its implementation and tests live in the Lake package at the root.
`formal/` is the default directory of the formal base, so the `kukw.config.toml` of this repository does not set `formalDir` ([decision 0012](docs/decisions/0012-call-requirements-and-specs-the-formal-base-and-set-its-directory-in-kukw-config-toml.md)); it names the files of the implementation and the tests with `code` ([decision 0014](docs/decisions/0014-name-the-files-of-the-implementation-and-the-tests-with-glob-patterns-in-kukw-config-toml.md)).

| Path | Holds |
| --- | --- |
| `formal/Requirements/` | Kukw's own clarified requirements, one module per requirement area (see [Writing a requirement](#writing-a-requirement)). |
| `formal/Specs/` | Kukw's own specs. Each module holds one Veil model, its properties, its model checks and the proofs of its properties, or the Lean definitions of one part of the system and the theorems about them ([decision 0006](docs/decisions/0006-formalize-in-lean-without-veil-what-needs-no-transition-system.md)), and is named after what it models, not after a requirement area. |
| `Kukw/` | The implementation, which projects that depend on Kukw use. |
| `Main.lean` | The `kukw` executable, which runs the command of `Kukw/Cli.lean`. |
| `KukwTest/` | The tests in Lean. A module tests the module of `Kukw/` of the same name; `KukwTest/Axioms.lean` checks the axioms of the implementation and the tests, and imports every module of both. |
| `scripts/` | Scripts that CI runs, their tests, the tests that run the `kukw` command as a user runs it, such as `scripts/test-next-id.py`, and the tests that check the files of this repository, such as `scripts/test-toolchain.py`. A test file is named `test-*.py` or `*-test.py`, so that `scripts/run-tests.py` runs it with the others. |
| `kukw.config.toml` | The settings of Kukw for this repository: the files of the implementation and the tests, `Kukw/`, `KukwTest/` and `Main.lean` with `--`, and the scripts in `scripts/` with `#`, whose trace link comments `kukw check-links` checks. A new kind of file of the implementation or the tests is added to it. |
| `.kukw/` | Local working state and cache of Kukw. Ignored by git; nothing tracked is stored in it. |

- `formal/` is a Lake package that requires the root package with `path = ".."` and shares its dependencies. Build it with `lake build` in `formal/`. Its `lean-toolchain` and the revisions in its `lake-manifest.json` are the same as those of the root package: after changing them in the root package, run `lake update` in `formal/` too. `scripts/test-toolchain.py` checks this.
- A new module in `formal/Requirements/` or `formal/Specs/` is imported from the root module of its library, `formal/Requirements.lean` or `formal/Specs.lean`: `lake build` in `formal/` builds every module in these directories, but the `kukw` commands read only the modules that the root modules import.
- Every Lean file uses Lean's module system: it starts with `module`, marks what other modules use as `public`, and marks code that runs while elaborating as `meta`. A test that evaluates code with `#guard` or `run_cmd` also imports what it tests with `meta import`, in addition to the import it otherwise needs (`public import` for a file that uses the requirement commands). What both commands and the `kukw` command read, such as an environment extension, is not `meta`, and is kept in a module of its own, such as `Kukw/Requirement/Basic.lean`, which the module of the commands imports with `public meta import`, so that the commands also run in the modules that import it.
- `Requirements` imports from Kukw only the commands that declare requirements, and does not import Veil.
- A module of `Specs` that holds a Veil model imports Veil with `public import Veil`. `Specs` imports the requirements it links to, and from Kukw only what Kukw provides for writing specs, such as `Kukw.TraceLink`. A spec does not import the implementation it models.
- The root package does not depend on `formal/`. Kukw's implementation and tests link to its requirements with trace links (see [Writing trace links](#writing-trace-links)), not by importing them.

<a id="writing-a-requirement"></a>

### Writing a requirement

Clarified requirements are Lean declarations, as decided in [decision 0002](docs/decisions/0002-write-requirements-as-lean-declarations.md).

- Each requirement area has one module, `formal/Requirements/<Area>.lean`, named after the prefix of the area with only its first letter in upper case, such as `Req.lean` for `REQ`. It starts with `module` and `public import Kukw.Requirement`, and declares the area with `requirement_area` and then its requirements with `requirement`. A new area module is imported from `formal/Requirements.lean`. Requirement areas are independent of the `area:` labels on GitHub.
- The ID of a requirement is the prefix of its area, an underscore, and the number after the highest number used in the area so far, counting withdrawn IDs, starting at `001` and padded with leading zeros to three digits, such as `CORE_001` or `CORE_1000`. `lake exe kukw next-id <AREA>`, run at the root of the repository after `lake build` in `formal/`, prints it. An ID is never changed or reused, and a requirement stays in the module of its prefix. A requirement that is not clarified yet has no ID and is referred to by the number of its Issue, such as `#123`.
- The doc comment is the statement of the requirement. `formalLevel` is the formal level decided during clarification. The `acceptance` section declares the acceptance criteria, if there are any, as decided in [decision 0009](docs/decisions/0009-link-specs-and-tests-to-named-acceptance-criteria.md): each with a doc comment that states it and a name, which links use as `<ID>.<name>`.
- A criterion states one claim, so that a property, a theorem or a test can be linked to it on its own; a claim that is partly formalized and partly tested is split into two criteria. Together, the criteria cover the statement. Names are short, in `snake_case`, and say what the criterion is about, such as `prints_id`.
- During clarification, each criterion of a requirement whose decided formal level is "specified" or higher is marked `formalized`, when a spec formalizes it, or `tested` with the reason why it is not, such as the boundary of the model. A criterion is marked `tested` only when it cannot be formalized well, not because it is easier to test. The criteria of a requirement whose formal level is "none" are not marked.
- The statement and the acceptance criteria explain the requirement on their own. What was learned during clarification is written into them; the questions themselves are not recorded. Write only what the requirement demands, and keep it short. If a requirement becomes complex, try to split it into simpler requirements.
- A requirement that is no longer wanted is withdrawn, as decided in [decision 0007](docs/decisions/0007-withdraw-a-requirement-with-a-declaration-that-keeps-its-id.md): its declaration is replaced by `withdrawn_requirement <ID>` in the module of its area, whose doc comment gives the reason, such as `/-- Replaced by CORE_005, which covers both cases. -/`. The links to it are removed in the same pull request, and its Issue is closed as described under [Status](#moving-information-from-a-to-b). A withdrawal is never removed, and a requirement leaves its module only by being withdrawn: Kukw cannot detect a violation of either rule, so review checks them.
- The requirement holds no status and no links to its artifacts. Its status is kept in the labels of its Issue (see [above](#moving-information-from-a-to-b)), and artifacts link to the requirement (see [Writing trace links](#writing-trace-links)).

```lean
/-- Kukw shall print its version with `kukw --version`. -/
requirement CORE_001 where
  title := "Show the version"
  formalLevel := .proved
  acceptance
    /-- `kukw --version` prints `kukw` followed by the version on standard output. -/
    criterion prints_version tested "the output is at the boundary of the model"
    /-- The version follows Semantic Versioning. -/
    criterion semantic_version formalized
```

<a id="writing-trace-links"></a>

### Writing trace links

Specs, implementations and tests link to the requirements they serve, as decided in [decision 0004](docs/decisions/0004-link-specs-with-a-command-and-lean-code-with-comments.md); specs and tests link to the individual acceptance criteria, as decided in [decision 0009](docs/decisions/0009-link-specs-and-tests-to-named-acceptance-criteria.md); the implementation and the tests also name the spec declarations they follow and check, as decided in [decision 0010](docs/decisions/0010-link-implementation-and-tests-to-spec-declarations.md).
A requirement does not link to its artifacts.

- **Specs** link the declarations that formalize an acceptance criterion with the `formalizes` command of `Kukw.TraceLink`, written after the declarations it names. It names a criterion, never the requirement alone. Lean checks the criterion and the declarations when `formal/` is built.
  - A property of a Veil model is linked inside the model, after `#gen_spec` and `#gen_theorems`. Its proof is every theorem that `#gen_theorems` adds for the verification conditions of the model, which `formalizes` records, so model checks and proofs are linked through the properties they check.

    ```lean
    safety [single_leader] leader N ∧ leader M → N = M
    #gen_spec
    #gen_theorems
    formalizes CORE_001.one_leader with single_leader
    ```

  - A theorem proved by hand, such as one about the Lean definitions of a spec, is linked with the proposition that it proves, which Lean checks against the theorem, unfolding only reducible definitions: write the proposition as the theorem states it, not as it computes. One link names one theorem.

    ```lean
    formalizes CORE_001.semantic_version as ∀ v, isSemVer (render v) with render_isSemVer
    ```

  - Other declarations, such as the actions of a Veil model, may be linked to a requirement whose decided formal level is below "proved".

- **Implementation** (`Kukw/`, `Main.lean`) and **tests** (`KukwTest/`, and the tests in `scripts/`) link with a comment `-- kukw: implements <ID>` or `-- kukw: tests <ID>.<name>` on a comment-only line directly above the declaration or command they link, above its doc comment if it has one. The implementation links the requirement; a test links the criteria it checks, also a criterion marked `formalized` when the test checks the claim of the spec with representative values. A test written in another language uses the line comment of that language, such as `# kukw: tests REQ_001.prints_id` directly above a test method in Python. The marker `kukw:` is matched without regard to case, and this repository always writes it in lower case. Several references are separated by commas, and several such lines may stand above the same declaration or command. These links are not checked when the code is built: `kukw check-links` checks that they name declared requirements and criteria of requirements that are not withdrawn, and that every criterion marked `tested` has a test that links to it. It reads every line of the files that `kukw.config.toml` names whose text, after leading whitespace, starts with their line comment, also in a string or a block comment, so a line of a fixture or an example that starts with the line comment and `kukw:` is written another way, such as in a string of its own. Review checks that a comment stands directly above the declaration or the command that it links.

  ```lean
  -- kukw: implements CORE_001
  /-- Entry point of the `kukw` command. -/
  public def main (args : List String) : IO UInt32 := do
  ```

  - Code that follows a declaration of a spec, such as a function of the spec or an action of a Veil model, names it after a semicolon and `follows`; a test that checks the claim of a theorem or a property of a spec with representative values names it after a semicolon and `checks`, also a test that runs the `kukw` command as a user does. A declaration is named by its full Lean name in `formal/`, written as identifiers separated by dots without `«»`, such as `RequirementIdText.nextNumber`; several names are separated by commas. `follows` stands only after `implements` and `checks` only after `tests`, and `checks` names only theorems and properties. A named declaration does not have to be linked with `formalizes`. Kukw reads this form with `Kukw.TraceComment.parse?`. `kukw check-links` checks that every name is a declaration of `formal/`, and that `checks` names a theorem or a property of a Veil model. Review checks that the implementation and the tests that relate to a spec name its declarations.

    ```lean
    -- kukw: implements CORE_001; follows Version.render
    def render (v : Version) : String := ...

    -- kukw: tests CORE_001.semantic_version; checks Version.render_isSemVer
    #guard ...
    ```

<a id="rules-for-specs-and-proofs"></a>

### Rules for specs and proofs

- **Never weaken a spec to make a check pass.** If a counterexample, a failed proof or a failing test suggests that the requirement or the spec is wrong, go back to clarification. If the implementation is wrong, fix the implementation.
- **No `axiom`, and no `sorry` or `admit` in the implementation or the tests.** Assumptions, such as assumptions about the environment, are stated explicitly in the spec, so that they stay linked to the requirement. No declaration of `Kukw/` or `KukwTest/` depends on an axiom other than Lean's standard ones, except the declarations listed in `KukwTest/Axioms.lean`, which depend on `sorryAx` to test its check; `lake test` checks this. `Main.lean` only runs `Kukw.Cli.main`, and is not checked. `kukw check-axioms` checks `formal/` ([decision 0013](docs/decisions/0013-check-the-axioms-of-the-formal-base-at-the-root-and-of-kukw-in-its-tests.md)).
- **A proof is checked by Lean.** A requirement reaches the formal level "proved" (`formal: proved`) only when its proofs are complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`). The library `Specs` in `formal/` sets `veil.smt.trust` to `false` and `veil.violationIsError` to `true`; a spec does not change either option. A goal that Veil cannot reconstruct is proved by hand, or, in the proofs of a requirement below "proved", left as `sorry`.
- **Proofs of a requirement to be proved are complete when they are linked.** Its spec links only properties of Veil models, inside their models after `#gen_theorems`, and theorems with their propositions, and is merged with its complete proofs ([decision 0005](docs/decisions/0005-check-the-axioms-of-proofs-by-the-decided-formal-level.md), [decision 0009](docs/decisions/0009-link-specs-and-tests-to-named-acceptance-criteria.md)). `kukw check-axioms` checks this.
- **Every criterion to be formalized is formalized, and every criterion to be tested is tested.** `kukw check-links` checks that a spec links to every criterion marked `formalized`, and a test to every criterion marked `tested`.
- Specs, proofs, implementations and tests link to the requirement they serve (see [Writing trace links](#writing-trace-links)).

<a id="validating-a-requirement"></a>

### Validating a requirement

A requirement is validated, and goes back after a finding, as described in [docs/vision.md](docs/vision.md#validation) and decided in [decision 0011](docs/decisions/0011-validate-a-requirement-against-its-intent-and-go-back-by-cause.md).
This repository applies it as follows.

- **When.** A requirement is validated on `main`, once the pull request that gives it `stage: implemented` is merged.
- **Who.** An agent or a contributor may run the checks and draft the record. The maintainer decides whether the requirement is accepted.
- **How.** Each acceptance criterion is checked by running Kukw as a user would: at the root of this repository, and in a throwaway project where a criterion needs a case that this repository does not have. Running the tests does not count as validation. The statement and the criteria are then checked against the intent of the requirement and against the decisions that its Issue lists under "Related decisions". If the Issue has no "Related decisions", they are added, and the criteria are checked against them, before the requirement is validated.
- **Record.** A comment headed `## Validation` on the requirement Issue gives the commit of `main` that was validated, a table with what was observed for each criterion, and the verdict. It lists the observations that no criterion covers, each with the Issue that follows it up. Each round of validation is a new comment.
- **Accepted.** The maintainer sets `stage: validated`, and closes the Issue when the requirement has also reached its decided formal level (see [Status](#moving-information-from-a-to-b)).

A finding sends the requirement back as far as its cause, also after it was validated.

- A criterion that does not hold, found during validation or later, is reported as a bug Issue, which the pull request that fixes it closes.
- A requirement that the maintainer does not accept during validation is clarified again in its own Issue; the `## Validation` comment records the finding.
- Any other finding outside validation is reported as a bug Issue. Its "Suspected cause" is the reporter's guess, and its options name the rows of the table below; an observation that no criterion covers is reported as "Unknown" or "The requirement is wrong or incomplete".

The maintainer decides the cause, reopens the requirement Issue if it was closed, changes its `stage:` label (and its `formal:` label only for a spec that does not match the requirement), and comments there with the cause and the Issue or comment of the finding.

| Cause | Requirement Issue | Then |
| --- | --- | --- |
| "The requirement is wrong or incomplete". This includes a criterion that contradicts an accepted decision, behavior that the maintainer wants and no criterion states, and a requirement whose criteria all hold and that the maintainer does not accept. | Reopened if it was closed; `stage: clarified`. | It is clarified again in its Issue and changed under the same ID, unless clarification splits off a separate behavior as a new requirement Issue or withdraws the requirement (see [Writing a requirement](#writing-a-requirement)). |
| "The spec does not match the requirement". | Reopened if it was closed; `stage: clarified`; `formal:` lowered to the level that the specs still reach, or removed. | The spec is changed, and model checking and proofs are repeated. |
| "The implementation does not match the requirement or the spec", or "The tests do not match the requirement or the spec", so that a criterion does not hold. | Reopened if it was closed; `stage: implemented`. | A pull request fixes them and closes the bug Issue. |
| "Unknown". | If a criterion does not hold: reopened if it was closed, and `stage: implemented`. Otherwise unchanged. | The cause is found in the bug Issue, and the requirement follows the row of that cause. |
| An observation that no criterion covers, and that the maintainer does not want stated in the requirement. | Unchanged. | It is fixed as a bug, or becomes a new requirement Issue. |

- When the change to a requirement is agreed in its Issue, or its spec is found not to match it, one pull request makes the change and brings the requirement in `formal/Requirements/` and what the change makes stale in the specs, proofs, implementation and tests up to date. It refers to the requirement Issue with `Refs #123`, closes the bug Issue, if there is one, and sets the labels as for a new requirement: `formal:` to the level that its specs reach, which stays when the change does not touch a criterion marked `formalized` or the specs linked to the requirement.
- A requirement that went back to `stage: clarified` because it is wrong or incomplete is not ready for a spec or an implementation until its change is agreed in its Issue, as for a new requirement. When only its spec does not match it, the pull request that changes the spec can start at once.
- After any of these, the requirement is validated again.

## Coding conventions

- Lean 4 code follows the naming conventions of the Lean 4 core library and Mathlib.
- The Lean toolchain in `lean-toolchain` matches the pinned Veil revision. See [decision 0001](docs/decisions/0001-align-lean-toolchain-with-veil.md). `scripts/test-toolchain.py` checks this after `lake build`, with the checkout of Veil in `.lake/packages/`.
- Public definitions have doc comments.
- Comments in source code, scripts and workflows explain the code. They do not refer to decision records or repeat what those records decide.

## Documentation conventions

- Documentation is written in Markdown.
- Diagrams in Markdown are written in [Mermaid](https://mermaid.js.org/) code blocks (`` ```mermaid ``), not as ASCII art or images, so that they can be reviewed as text and rendered by GitHub.
- Sections that other documents link to carry an explicit anchor (`<a id="..."></a>`), so that links survive changes to the heading text.
- Examples use clearly fictional Issue numbers, such as `#123`, rather than numbers of real Issues.

<a id="decisions"></a>

## Decisions

Decisions about the architecture, the formats or the tools of Kukw that choose one option among alternatives are recorded as Architecture Decision Records (ADRs) in [docs/decisions/](docs/decisions/), following [MADR 4.0](https://adr.github.io/madr/) (see [decision 0000](docs/decisions/0000-use-markdown-architectural-decision-records.md)).
A change to the v1.0 goal is also recorded in a decision record.

A change to the rules in this file, in [AGENTS.md](AGENTS.md) or in the Issue and pull request templates does not need a decision record, unless it also makes a decision described above (for example, it supersedes an accepted record).
The change itself is the record, and the description of its pull request gives the reason.
When a decision record is required, the rules are updated in the same pull request.

Decision records:

- Copy [the template](docs/decisions/adr-template.md) to `docs/decisions/NNNN-title-with-dashes.md`, using the next free number.
- Propose the record in a pull request with `status: proposed`.
- If the proposal is accepted, set `status: accepted` in the pull request; the record takes effect when the pull request is merged.
- If the proposal is rejected, either merge it with `status: rejected` to keep the reasoning, or close the pull request.
- An accepted record is not changed in substance. A new record supersedes it, and the old record's status is set to `superseded by ADR-NNNN`.
- A decision record describes the situation at the time it was made, so it may contain time-bound facts.
- A decision record decides about Kukw itself or for every target project, Kukw included. It contains nothing that only describes how this repository applies Kukw to itself, such as the names of its requirement areas, the contents of its `formal/` or its CI steps for them. Those are rules in this file, and the pull request that makes them gives the reasons. Removing such parts from an accepted record does not change it in substance.
- A record that names a condition for revisiting it is listed in the decisions to revisit in [ROADMAP.md](ROADMAP.md#revisit).

## Versioning and releases

- Kukw uses [Semantic Versioning](https://semver.org/). While the major version is 0, minor versions may contain breaking changes.
- Releases are tagged `vX.Y.Z` on `main` and published as GitHub Releases with release notes.
- A milestone is closed and released when its exit criteria in [ROADMAP.md](ROADMAP.md#current-milestone) are met.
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
4. Open a pull request that sets `Kukw.version` to `A.B.C-dev`, where `A.B.C` is the version of the next release, titled `chore: start the development of vA.B.C`. When the release closes a milestone, the same pull request replaces the "Current milestone" section of [ROADMAP.md](ROADMAP.md#current-milestone) with the "Next milestone" section (see [Planning](#planning)), and when it is merged, the maintainer closes the GitHub Milestone of the released version.

If the release workflow fails before it creates the release, delete the tag on GitHub and locally (`git push origin :refs/tags/vX.Y.Z`, `git tag -d vX.Y.Z`). The workflow runs as it is at the tagged commit, so tagging the same commit again runs it the same way. If the cause is in the repository, fix it in a pull request, and tag the commit that squash-merging that pull request added to `main` instead, as in step 2. If the cause is the tag itself, such as a tag on the wrong commit, tag the right commit.

## License

By contributing, you agree that your contributions are licensed under the [Apache License, Version 2.0](LICENSE).
