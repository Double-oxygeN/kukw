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
    req["Draft requirements<br/>(natural language)"]
    clar["Clarification<br/>(Q&A with agent)"]
    spec["Formal spec<br/>(Veil or Lean 4)"]
    mc["Model checking<br/>(Veil)"]
    proof["Proof<br/>(Lean 4)"]
    impl["Implementation & tests<br/>(any target language)"]
    run["Running & validation"]

    req --> clar --> spec --> mc --> proof --> impl --> run
    spec -. "Lean spec" .-> proof
    clar -. "verification level: untested, tested" .-> impl
    mc -. "verification level: modelChecked" .-> impl
    run -- feedback --> req
    run -. "not accepted<br/>(requirement or spec wrong)" .-> clar
    run -. "criterion does not hold<br/>(implementation wrong)" .-> impl
    mc -. "counterexample" .-> clar
    proof -. "failed proof" .-> clar
    impl -. "failing test<br/>(requirement or spec wrong)" .-> clar
```

| Step | Input | Output | Main actor |
| --- | --- | --- | --- |
| Draft requirements | Stakeholder intent, existing docs or code | Draft requirements in natural language | Human |
| Clarification | Draft requirements | Requirements with stable IDs, their acceptance criteria, the verification level of each criterion, the accepted decisions they touch, and the cases outside normal use that they leave out on purpose | Agent asks, human answers |
| Formal spec | Requirements | Veil models of the system and its properties, or Lean definitions and theorems | Agent drafts, human reviews |
| Model checking | Veil models | Checked models or counterexamples | Tool (Veil) |
| Proof | Model-checked Veil models, and Lean specs | Lean 4 proofs of the properties | Agent drafts, Lean checks |
| Implementation & tests | Requirements, and their specs where they exist | Code and tests in the target language, the code linked to the spec that it follows, and the tests to the acceptance criteria that they check | Agent drafts, human reviews |
| Validation & feedback | Implemented requirements and the running system | Validated requirements, or the cause for which a requirement goes back; observations that become draft requirements or change requirements | Agent checks, human decides |

The cases outside normal use that clarification goes through, such as errors of the user and an environment that is not set up, are listed in [docs/clarification.md](clarification.md#cases-outside-normal-use).

A counterexample from model checking, a failed proof, or a failing test is not just an error.
It is evidence that the requirement, the spec, or the implementation is wrong.
If the requirement or the spec is wrong, the response is to **go back to clarification**.
If the implementation is wrong, the response is to fix the implementation.
In no case is the spec weakened until it passes.

<a id="terms"></a>

### Terms connect the steps

A proof speaks only of the declarations of a spec.
What it proves holds of the running system as far as each of these declarations has a counterpart in the code.
A term of the glossary is the name under which a requirement, a proposition of a spec and the code speak of the same thing, such as "reserved" in a warehouse: the criteria refer to it, one declaration of the specs represents it, the propositions use this declaration, and the code follows it.
So a reader can follow a word of a requirement to what is proved of it, and to the code of which the proof is meant to hold.

That every word of a proposition is a term is the ideal, and it is not reached at once.
Terms come up in every step of the cycle, one after another:

| Step | What happens to terms | Example |
| --- | --- | --- |
| Draft requirements, clarification | A word that people may understand in different ways is defined as a term. | Is an item that is "reserved" still in stock? |
| Formal spec | A declaration is chosen for each term, and shows what the definition left open. A word that a proposition needs and that no requirement explains becomes a term. A word that stands for two things becomes two terms. | An action needs "available": in stock, and reserved for no order. |
| Model checking, proof | A counterexample or a failed proof shows that a term means something else than was thought. | Two orders reserve one item, because "reserved" said nothing of a second order. |
| Implementation & tests | The code follows the declarations of the terms. A term that nothing in the code corresponds to asks a question. | No code knows of a "broken truck", only of a report that one is broken. |
| Validation & feedback | An observation that no criterion explains shows a word that is missing or too vague. | Users take "shipped" to mean that the item has arrived. |

A term makes a difference between people visible, so an obvious word is worth defining too.
How a term is declared and linked, and what to ask when one is reviewed, is described in [docs/formal-base.md](formal-base.md#glossary).

<a id="validation"></a>

### Validation and the way back

The machines check only part of what a verification level claims: that the tests pass, that a model check passes, and that a proof is complete.
That the tests, the spec and the implementation that follows the spec capture what an acceptance criterion means is judged by a person.
The person judges the artifacts of each criterion with a command of Kukw, which presents questions for its verification level one at a time, to answer with yes or no, and writes a signed record of the criterion when every answer is yes.
The judgment counts while the requirement and each artifact linked to the criterion have the content that was judged; a change to either makes it stop counting, and the criterion is judged again.
A term of the glossary is judged on its own in the same way: whether the declaration that represents it, and the code that follows this declaration, treat what it names adequately. A change to these asks only for the term to be judged again, unless they are linked to a criterion too; a change to the definition of the term changes what the criteria that refer to it state, so they are judged again too.
The artifacts may be judged in any step, such as right after a spec or a test is written, or all of them before validation.

Validation starts once a requirement is implemented, each of its acceptance criteria has reached the verification level decided for it, and the judgment of the artifacts of each criterion counts.
Validation checks each acceptance criterion in the running system, by using it as a user would.
Passing tests are a precondition of validation, not part of it: running them again does not check a criterion in the running system.
It also checks the requirement against its intent and against the accepted decisions it touches, which clarification lists and checks the criteria against.
This finds what no model check, proof or test finds: a requirement whose criteria all hold and that is still not what was intended.
An agent may run the checks and draft the record; the human who owns the requirement decides whether it is accepted.
The result is recorded where the project tracks the status of its requirements, with the version that was validated, what was observed for each criterion, and the verdict. Observations that no criterion covers are recorded with it, each with where it is followed up. An observation of a case that clarification left out on purpose ([docs/clarification.md](clarification.md#outcome-of-a-case)) refers to the record of that case instead, and needs no follow-up while the owner still accepts its reason.
When the owner accepts it, the requirement reaches the stage "validated", and it is done when each of its criteria has also reached its decided verification level.

A finding, from validation or later, sends the requirement back as far as its cause, also when it was validated:

- If the requirement or the spec is wrong or incomplete, including when every criterion holds and the owner does not accept the requirement, it goes back to clarification, as stage "clarified". A wrong or incomplete requirement is changed under the same ID, unless clarification splits off a separate behavior as a new draft requirement or withdraws its ID; a spec that does not match the requirement is changed. The steps after it are repeated for what the change makes stale.
- If a criterion does not hold because the implementation or the tests are wrong, it goes back to stage "implemented", and they are fixed.
- An observation that no criterion covers, that was not left out on purpose, and that the owner does not want in the requirement, is fixed as a defect or becomes a new draft requirement. The stage does not change.
- While the cause is not known, the requirement goes back to stage "implemented" if a criterion does not hold, and otherwise keeps its stage. Once the cause is known, it follows the case of that cause.

A requirement that goes back no longer counts as done.

The change to the requirement or the spec sets the verification level that each criterion it touches has reached to the level that its specs and tests reach; the level that another criterion has reached stays. When the spec does not match the requirement, the levels of the criteria that it formalizes are lowered at once, because the levels that they claimed do not hold.
After it goes back, the requirement is validated again.

## Principles

### 1. Incremental, not waterfall

Requirements do not need to be complete before work starts.
A requirement moves through the steps of the cycle as soon as it is clear enough, and feedback from finished parts shapes the draft requirements that are still open.
Each requirement progresses on its own, so different parts of a project can be at different stages at the same time.

<a id="formalize-what-matters"></a>

### 2. Formalize what matters, when it matters

Formalization is a cost, so Kukw does not require all of a project to be formalized.
Teams choose how far to take each acceptance criterion of a requirement: during clarification, each criterion gets its verification level, "untested" (clarified, and not tested), "tested", "modelChecked" or "proved".
A requirement has no level of its own: the strength of each guarantee is stated where it is checked.
The framework keeps this explicit, so that it is always visible which guarantees exist and which do not.

<a id="adoptable-by-existing-projects"></a>

### 3. Adoptable by existing projects

Kukw can be introduced into an existing codebase at any time.
Existing behavior is captured as requirements only where it is needed, starting from the parts that change or carry the most risk.
Code without a link is allowed. It may serve no requirement, or one whose criteria are only tested.

<a id="language-agnostic-targets"></a>

### 4. Language-agnostic targets

Requirements and specs are written in Lean 4 and Veil, whatever language the target project is implemented in.
This lets Kukw check by machine that a model satisfies the properties that formalize its requirements, which specifications in natural language cannot offer.
Review is then focused on two questions: whether a formalized requirement captures the intent, and whether the implementation follows the verified model.
Implementations and tests are produced in whatever language the target project uses.
Agents write them with the verified model as a reference, and traceability keeps them linked to it.
Target languages are supported through adapters, so new languages can be added without changing the core.

<a id="traceability"></a>

### 5. Traceability

From a requirement, a reader gets to what shows that it holds, and back.
For a criterion at "modelChecked" or "proved", these are its specs, its proofs, and the code that corresponds to them; for one at "tested", its tests.
When a requirement changes, Kukw can tell which of these artifacts are now stale.
Code of a criterion below "modelChecked" has no link; where the criterion has tests, they lead to it.

<a id="questions-over-guesses"></a>

### 6. Questions over guesses

When a requirement is ambiguous, Kukw and its agents ask instead of assuming.
Questions and answers are the means by which ambiguity is removed while a requirement is clarified and formalized, so that the requirement states exactly what is intended.
This precision is what verification relies on: a model check or a proof against a statement that does not capture the intent can pass vacuously and let unwanted behavior through.

<a id="humans-decide-agents-assist"></a>

### 7. Humans decide, agents assist

Agents draft clarifying questions, specs, proofs, implementations and tests, and run the checks of validation.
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
| B3: Self-hosting | Kukw makes every new feature of a target project go through the cycle, up to the verification level decided for each of its acceptance criteria during clarification, and CI enforces this. |

<a id="terminology"></a>

## Terminology

| Term | Meaning |
| --- | --- |
| Requirement | What a project has declared that its system must do or satisfy, in natural language and under a stable ID. Before it is declared, it is a draft requirement, and when its ID is withdrawn, there is none any more. |
| Draft requirement | What is to become a requirement and has no ID yet, wherever a project keeps it, such as in an issue tracker or in the minutes of a meeting. It becomes a requirement when it is clarified and declared. Kukw does not see it. |
| Acceptance criterion | One of the statements of a requirement, each with a name, that tell whether the requirement is met. |
| ID | A text of the form of the ID of a requirement, such as `CORE_001`, also when no requirement has it. It is in use when a requirement is declared with it or when it is withdrawn. |
| Clarification | A question about a draft requirement, or about a requirement that goes back, and its answer. |
| Term | A word or phrase that the glossary of the formal base defines, once for all requirements. A spec links to it the declaration that represents what it names, and code follows this declaration, but a word is a term also without them (see [Terms connect the steps](#terms)). |
| Specification (spec) | A formal description of a requirement, written in Veil or Lean 4. |
| Property | A statement about a spec that must hold, such as an invariant or a temporal property. |
| Formal base | The requirements and specs of a target project, which Kukw builds and checks as a Lean package of their own. They live in `formal/` at the root of the project, or in the directory that `kukw.config.toml` sets (see [docs/formal-base.md](formal-base.md)). |
| Target project | A project whose development is supported by Kukw. Kukw itself is one. |
| Adapter | The component that connects Kukw to a target language: code layout, test runner and test generation. |
| Step | One activity of the Kukw cycle, such as clarification or model checking. |
| Stage | How far a single requirement has progressed toward delivery: draft, clarified, implemented, validated. Draft is the stage of a draft requirement, which only the project tracks. A requirement goes back to an earlier stage when a finding shows that it, its spec or its implementation is wrong (see [Validation and the way back](#validation)). |
| Verification level | How strongly an acceptance criterion is guaranteed: untested, tested, modelChecked, proved. The level a criterion should reach is decided during clarification, and the level it has reached is tracked separately from the stage of its requirement. A requirement has no level of its own. |
| `.kukw/` | Local working state and cache of Kukw. It is not tracked by git. Requirements and specs are stored in tracked locations instead. |
