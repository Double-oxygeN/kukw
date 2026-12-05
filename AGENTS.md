# AGENTS.md

This project develops Kukw framework, which promotes development based on requirements analysis and formalized specifications.
The main language is Lean 4, and this project also proceeds with development by applying its own framework (bootstrapping).

## Read first

- [docs/vision.md](docs/vision.md): purpose, the Kukw cycle, principles and terminology.
- [ROADMAP.md](ROADMAP.md): the v1.0 goal, the current milestone, interim arrangements that complete the rules elsewhere until their end condition is met, and decisions to revisit.
- [CONTRIBUTING.md](CONTRIBUTING.md): where information lives, planning, Issues, labels, branches, commits and pull requests. Agents follow it like any contributor.
- GitHub Issues: themes, open questions, unclarified requirements and the status of requirements. Read them with `gh` (for example `gh issue list --label "type: theme"`).
- [docs/decisions/](docs/decisions/): decisions that are already made (MADR 4.0). Do not reopen them without a new decision record.

## Rules for agents

### Ask instead of guessing

Kukw exists to remove ambiguity from requirements by asking questions. Agents working on Kukw do the same.

- If a requirement, Issue or instruction is ambiguous, ask the user before acting on an interpretation.
- When you make an assumption that the user did not confirm, state it explicitly in the pull request or reply.
- Record decisions in the related Issue or in a decision record, not only in a conversation.

### Specs and proofs

- Never weaken a spec, property or theorem statement to make model checking or a proof pass. If the spec looks wrong, report it and ask.
- Do not add `sorry`, `admit` or `axiom` unless the user asks for it. If one is added, reference a tracking Issue in a comment next to it.
- Do not change the meaning of a requirement that has reached `stage: clarified` or later without the user's approval.
- Keep trace links up to date: specs, proofs, implementations and tests reference the requirement they serve.

### Git and GitHub

- Never push to `main`. Work in a topic branch and open a pull request (see [CONTRIBUTING.md](CONTRIBUTING.md#branches)).
- Commit, push, or create GitHub objects (Issues, labels, milestones, releases) only when the user asks.

### Documentation

- Draw diagrams in Markdown as Mermaid code blocks, never as ASCII art.
- Keep the categories of information apart (see [CONTRIBUTING.md](CONTRIBUTING.md#where-information-lives)): do not put time-bound statements into stable documents, and do not copy GitHub content into the repository.
- Write decision records in MADR 4.0 format, starting from [the template](docs/decisions/adr-template.md).

### Before finishing

- Run the checks that apply to your change (see [CONTRIBUTING.md](CONTRIBUTING.md#required-checks) and the [interim arrangements](ROADMAP.md#interim-arrangements)).
- Report results faithfully: say which checks failed or were skipped.

## When docs and code disagree

Follow the conventions in the existing code, and point out the inconsistency in your final reply.
