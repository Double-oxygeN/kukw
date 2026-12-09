# Kukw Vision

This document describes what Kukw is meant to be and the principles that guide its development.
It is the reference point for the [roadmap](../ROADMAP.md) and the [contribution rules](../CONTRIBUTING.md).

## Purpose

Kukw is a development framework built on the ideas of **spec-driven development (SDD)**.
It helps teams, with the support of AI agents, to

1. analyze requirements and remove ambiguity from them,
2. formalize them into specifications,
3. verify those specifications, by model checking where a spec is a model, and by proof,
4. derive implementations and tests from the verified specifications, and
5. feed what is learned from running the result back into the requirements.

Kukw is written in Lean 4, but the projects it supports may be written in **any language**.

<a id="the-kukw-cycle"></a>

## The Kukw cycle

```mermaid
flowchart LR
    req["Requirements<br/>(natural language)"]
    clar["Clarification<br/>(Q&A with agent)"]
    spec["Formal spec<br/>(Veil or Lean 4)"]
    mc["Model checking<br/>(Veil)"]
    proof["Proof<br/>(Lean 4)"]
    impl["Implementation & tests<br/>(any target language)"]
    run["Running & validation"]

    req --> clar --> spec --> mc --> proof --> impl --> run
    spec -. "Lean spec" .-> proof
    clar -. "formal level: none" .-> impl
    spec -. "formal level: specified" .-> impl
    mc -. "formal level: model-checked" .-> impl
    run -- feedback --> req
    mc -. "counterexample" .-> clar
    proof -. "failed proof" .-> clar
    impl -. "failing test<br/>(requirement or spec wrong)" .-> clar
```

| Step | Input | Output | Main actor |
| --- | --- | --- | --- |
| Requirements | Stakeholder intent, existing docs or code | Requirements in natural language | Human |
| Clarification | Requirements in natural language | Clarified requirements with stable IDs, their acceptance criteria, and for each criterion whether it is formalized or tested | Agent asks, human answers |
| Formal spec | Clarified requirements | Veil models of the system and its properties, or Lean definitions and theorems | Agent drafts, human reviews |
| Model checking | Veil models | Checked models or counterexamples | Tool (Veil) |
| Proof | Model-checked Veil models, and Lean specs | Lean 4 proofs of the properties | Agent drafts, Lean checks |
| Implementation & tests | Clarified requirements, and their specs where they exist | Code and tests in the target language, linked to the requirement and its spec | Agent drafts, human reviews |
| Validation & feedback | Running system | Observations that become new or changed requirements | Human |

A counterexample from model checking, a failed proof, or a failing test is not just an error.
It is evidence that the requirement, the spec, or the implementation is wrong.
If the requirement or the spec is wrong, the response is to **go back to clarification**.
If the implementation is wrong, the response is to fix the implementation.
In no case is the spec weakened until it passes.

## Principles

### 1. Incremental, not waterfall

Requirements do not need to be complete before work starts.
A requirement moves through the steps of the cycle as soon as it is clear enough, and feedback from finished parts shapes the requirements that are still open.
Each requirement progresses on its own, so different parts of a project can be at different stages at the same time.

### 2. Formalize what matters, when it matters

Formalization is a cost, so Kukw does not require all of a project to be formalized.
Teams choose which requirements to formalize and how far to take them.
The formal level decided for a requirement may be "none" (clarified, but not formalized), "specified", "model-checked", or "proved".
For a requirement that is formalized, it is also decided for each of its acceptance criteria whether a spec formalizes it or tests check it, and why.
The framework keeps this explicit, so that it is always visible which guarantees exist and which do not.

### 3. Adoptable by existing projects

Kukw can be introduced into an existing codebase at any time.
Existing behavior is captured as requirements only where it is needed, starting from the parts that change or carry the most risk.
Code that is not linked to any requirement is allowed, and it stays visible as such.

### 4. Language-agnostic targets

Clarified requirements and specs are written in Lean 4 and Veil, whatever language the target project is implemented in.
This lets Kukw check by machine that a model satisfies the properties that formalize its requirements, which specifications in natural language cannot offer.
Review is then focused on two questions: whether a formalized requirement captures the intent, and whether the implementation follows the verified model.
Implementations and tests are produced in whatever language the target project uses.
Agents write them with the verified model as a reference, and traceability keeps them linked to it.
Target languages are supported through adapters, so new languages can be added without changing the core.

### 5. Traceability

Every artifact links back to the requirement it serves: requirement ↔ spec ↔ proof ↔ implementation ↔ test.
When a requirement changes, Kukw can tell which downstream artifacts are now stale.

### 6. Questions over guesses

When a requirement is ambiguous, Kukw and its agents ask instead of assuming.
Questions and answers are the means by which ambiguity is removed while a requirement is clarified and formalized, so that the requirement states exactly what is intended.
This precision is what verification relies on: a model check or a proof against a statement that does not capture the intent can pass vacuously and let unwanted behavior through.

### 7. Humans decide, agents assist

Agents draft clarifying questions, specs, proofs, implementations and tests.
Humans own the requirements and approve the decisions.
Machine checkers (Veil, Lean, test runners) are the final judges of correctness, not the agents.

<a id="bootstrapping"></a>

## Bootstrapping

Kukw is developed with Kukw.
Where the tooling does not support a step yet, the same cycle is followed by hand, using the formats the tooling will later read.
The levels below describe how far Kukw supports the development of a target project.
A level is reached when Kukw provides what the level describes for every target project, and Kukw's own development uses it.
The current level is stated in the [current state](../ROADMAP.md#current-state), and the level targeted for v1.0 in the [v1.0 goal](../ROADMAP.md#v1-goal).

| Level | Description |
| --- | --- |
| B0: Manual | The cycle is followed by hand. Requirements, specs and trace links are written in the agreed formats. |
| B1: Tracked | Kukw reads the requirements and specs of a target project and reports their status and trace links. |
| B2: Assisted | Agents, driven by Kukw, take part in clarification, formalization, proof and implementation of a target project. |
| B3: Self-hosting | Kukw makes every new feature of a target project go through the cycle, up to the formal level decided during clarification, and CI enforces this. |

<a id="terminology"></a>

## Terminology

| Term | Meaning |
| --- | --- |
| Requirement | A statement of what the system must do or satisfy, written in natural language. It gets a stable ID when it is clarified. |
| Clarification | A question about a requirement and its answer. |
| Specification (spec) | A formal description of a requirement, written in Veil or Lean 4. |
| Property | A statement about a spec that must hold, such as an invariant or a temporal property. |
| Target project | A project whose development is supported by Kukw. Kukw itself is one. |
| Adapter | The component that connects Kukw to a target language: code layout, test runner and test generation. |
| Step | One activity of the Kukw cycle, such as clarification or model checking. |
| Stage | How far a single requirement has progressed toward delivery: draft, clarified, implemented, validated. |
| Formal level | The strongest formal guarantee of a requirement: none, specified, model-checked, proved. It is tracked separately from the stage, because not every requirement is formalized. The level a requirement should reach is decided during clarification. |
| `.kukw/` | Local working state and cache of Kukw. It is not tracked by git. Requirements and specs are stored in tracked locations instead. |
