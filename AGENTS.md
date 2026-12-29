# AGENTS.md

This project develops Kukw framework, which promotes development based on requirements analysis and formalized specifications.
The main language is Lean 4, and this project also proceeds with development by applying its own framework (bootstrapping).
When Kukw's own mechanisms check this project, they treat it like any other target project and assume nothing that holds only here, such as GitHub or an implementation in Lean.

## Read first

- [docs/vision.md](docs/vision.md): purpose, the Kukw cycle, principles and terminology.
- [ROADMAP.md](ROADMAP.md): the v1.0 goal, the goal of the current milestone (and of the next milestone, once it is planned), the current state, interim arrangements, and decisions to revisit. The scope of a milestone and its own exit criteria are in the description of its GitHub Milestone, and the exit criteria that every milestone has are in [CONTRIBUTING.md](CONTRIBUTING.md#planning).
- [CONTRIBUTING.md](CONTRIBUTING.md): where information lives, planning, Issues, labels, branches, commits and pull requests. Agents follow it like any contributor.
- GitHub Issues: themes, open questions, unclarified requirements and the status of requirements. Read them with `gh` (for example `gh issue list --label "type: theme"`).
- [docs/clarification.md](docs/clarification.md): the cases outside normal use that the clarification of a requirement goes through, in every target project.
- [docs/formal-base.md](docs/formal-base.md): the form of the formal base, its requirements and specs, in every target project.
- [docs/trace-links.md](docs/trace-links.md): the trace link comments of the implementation and the tests in every target project.
- [docs/decisions/](docs/decisions/): the choices that hold, one per record (MADR 4.0). Do not reopen them without a new decision record.

## Rules for agents

### Ask instead of guessing

Kukw exists to remove ambiguity from requirements by asking questions. Agents working on Kukw do the same.

- If a requirement, Issue or instruction is ambiguous, ask the user before acting on an interpretation.
- When you make an assumption that the user did not confirm, state it explicitly in the pull request or reply.
- Make sure that decisions end up where [CONTRIBUTING.md](CONTRIBUTING.md#moving-information-from-a-to-b) says they belong, not only in a conversation. Propose the record to the user; writing it to GitHub follows the rules below.

### Specs and proofs

- Never weaken a spec, property or theorem statement to make model checking or a proof pass. If the spec looks wrong, report it and ask.
- Never add an `axiom`. State assumptions explicitly in the spec instead (see [CONTRIBUTING.md](CONTRIBUTING.md#rules-for-specs-and-proofs)).
- Do not add `sorry` or `admit` unless the user asks for it, and never in the implementation or the tests (see [CONTRIBUTING.md](CONTRIBUTING.md#rules-for-specs-and-proofs)).
- Do not change the meaning of a requirement that has reached `stage: clarified` or later without the user's approval.
- Keep trace links up to date: specs and tests link to the acceptance criteria that they serve, and implementations to the declarations of the specs that they follow (see [CONTRIBUTING.md](CONTRIBUTING.md#writing-trace-links)).

### Git and GitHub

- Never push to `main`. Work in a topic branch (see [CONTRIBUTING.md](CONTRIBUTING.md#branches)).
- Commit, push, and write to GitHub only when the user asks. Writing to GitHub includes opening, updating, merging or closing pull requests; creating, editing, commenting on or closing Issues; changing labels, milestones or sub-issues; and creating releases.
- Write commit messages as described in [CONTRIBUTING.md](CONTRIBUTING.md#commits): one line, followed by a `Co-Authored-By:` trailer for the agent. Pull request titles are the same single line, without the trailer.

### Documentation

- Draw diagrams in Markdown as Mermaid code blocks, never as ASCII art.
- Keep the categories of information apart (see [CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)): do not put time-bound statements into stable documents, and do not copy GitHub content into the repository.
- Write decision records in MADR 4.0 format, starting from [the template](docs/decisions/adr-template.md), one choice per record, as described in [CONTRIBUTING.md](CONTRIBUTING.md#decisions). Other documents and code do not link to decision records or cite their numbers.

### Before finishing

- Run the checks that apply to your change (see [CONTRIBUTING.md](CONTRIBUTING.md#required-checks) and the [current state](ROADMAP.md#current-state)).
- Report results faithfully: say which checks failed or were skipped.

## When docs and code disagree

When documentation and existing code disagree about conventions (naming, layout, style), follow the conventions in the existing code, and point out the inconsistency in your final reply.
When code disagrees with a requirement, a spec or a decision record, treat it as a possible bug: do not change either side on your own, report it and ask.
