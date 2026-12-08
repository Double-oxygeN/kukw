---
status: proposed
date: 2026-12-08
---

# Keep requirements and specs in a Lean package in `formal/`

## Context and Problem Statement

The Kukw cycle produces requirements, specs, model checks, proofs, implementations and tests (see [docs/vision.md](../vision.md#the-kukw-cycle)).
[Decision 0002](0002-write-requirements-as-lean-declarations.md) writes clarified requirements as Lean declarations in every target project, also when the code of the project is written in another language, and does not fix how these modules are laid out in a project.
For this repository, it places Kukw's own requirements in the library `KukwRequirements` of the same Lake package as the implementation, and leaves the rest of the directory layout to [#21](https://github.com/Double-oxygeN/kukw/issues/21), together with the role of `.kukw/`.

Kukw is developed with Kukw, following the cycle by hand where the tooling does not support a step yet, in the formats the tooling will later read (see [bootstrapping](../vision.md#bootstrapping)).
A layout that only Kukw uses would not exercise what other target projects will do.
Most target projects are not written in Lean, so their requirements and specs cannot live in a Lean package of their implementation: they need a Lean package of their own.

A spec is a Veil model of a part of a system, together with the properties that formalize its requirements.
Veil checks a model and proves its properties with commands written in the same `veil module … end` block as the model: `#model_check` and `sat trace` or `unsat trace` for model checking, and `#check_invariants` and `prove_veil_invariant_goal` for proofs.
All of them run when the module is built.
Veil runs `#model_check` compiled only in a file that uses Lean's module system (it starts with `module`), and falls back to a slower interpreter with a warning otherwise.
A file that uses the module system can import only files that use it too.
By default, `#check_invariants` trusts the results of the SMT solver and closes the goals it sends there with a `sorry`, which the source-text check for `sorry` does not see.

Where do the requirements, specs, model checks and proofs of a target project live, how does this repository follow the same layout, and what is `.kukw/`?

## Decision Drivers

* Kukw is laid out like any other target project, so that developing Kukw exercises what other projects do (bootstrapping).
* The layout works for a project in any language, and can be added to an existing project (principles 3 and 4 of the vision).
* Kukw can find the requirements and specs of a project without knowing how that project is organized.
* Projects that depend on Kukw do not receive Kukw's own requirements or specs.
* The tools are used the way they are meant to be: a Veil model and its checks stay together, and model checks run compiled.
* CI checks every spec, model check and proof on every change, and a proof is not counted unless Lean checked it.

## Considered Options

* A Lean package of its own in `formal/`, with a fixed layout inside
* Libraries in the Lean package of the project (`<Project>Requirements`, `<Project>Specs`)
* Any location and layout, declared in a configuration file

## Decision Outcome

Chosen option: "A Lean package of its own in `formal/`, with a fixed layout inside", because it is the only option that gives every project, Kukw included, the same layout, whatever language the project is written in, and it lets Lake, not review, keep the implementation independent of the requirements and specs.
The location `formal/` is the default of a setting that is added later (see [Location](#location)), which keeps the flexibility of the third option for existing projects.

### The formal package of a project

Every target project keeps its requirements and specs in a Lake package of its own, the formal package, in the directory `formal/` at the root of the project:

| Path in `formal/` | Holds |
| --- | --- |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The configuration of the formal package. It depends on Kukw, which also provides Veil. |
| `Requirements.lean`, `Requirements/` | The library `Requirements`: the clarified requirements of the project, one module `Requirements/<Area>.lean` per requirement area, declared as described in [decision 0002](0002-write-requirements-as-lean-declarations.md). The root module imports every area module. |
| `Specs.lean`, `Specs/` | The library `Specs`: the specs of the project. The root module imports every spec module. |

* `Requirements` and `Specs` are the default targets of the formal package, and each builds every module in its directory, also one that its root module does not import yet.
  So building the formal package runs every model check and every proof.
* The names `formal/`, `Requirements` and `Specs`, and the layout inside `formal/`, are the same in every project, so that Kukw finds them without a configuration.

### Specs, model checks and proofs

* Each module in `Specs/` holds one Veil model of a part of the system, such as a component or a protocol, together with its properties, its model checks and the proofs of its properties, in one `veil module … end` block.
  A module is named after what it models, such as `Specs/RequirementRegistry.lean`, not after a requirement area, because one model may serve requirements of several areas.
* The library `Specs` sets the option `veil.smt.trust` to `false` for all its modules, so that Veil reconstructs a Lean proof from every result of the SMT solver instead of trusting it.
  It also sets `veil.violationIsError` to `true`, Veil's default, so that a failed model check or proof is an error, not an info message, and fails the build.
  A spec does not change either option.
  A goal that cannot be reconstructed is proved by hand with `prove_veil_invariant_goal`, or left as a `sorry` that is tracked as described in the [rules for specs and proofs](../../CONTRIBUTING.md#rules-for-specs-and-proofs).
  This follows the maintainer's definition of the formal level "proved": a proof that is complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).
* How a spec, a model check or a proof links to the requirement it serves is decided in [#11](https://github.com/Double-oxygeN/kukw/issues/11) and [#17](https://github.com/Double-oxygeN/kukw/issues/17).

### Lean's module system

* Every Lean file of the formal package uses Lean's module system: it starts with `module`.
  Specs need it so that Veil runs their model checks compiled, and the requirements that specs import therefore need it too.
* The `requirement_area` and `requirement` commands make public declarations with their values exposed, so that specs can refer to them and read them.
  A requirement area module imports `Kukw.Requirement` with `public import`, and a spec module imports Veil with `public import Veil`.
  The commands keep working in files that do not use the module system.

### Imports

```mermaid
flowchart BT
    kukw["Kukw (with Veil)"]
    req["Requirements"]
    specs["Specs"]
    impl["Implementation and tests of the project"]

    req --> kukw
    specs --> kukw
    specs --> req
```

An arrow points from a library to a library it may import.

* `Requirements` imports from Kukw only the commands that declare requirements, and no Veil, so that requirements are built without Veil.
* `Specs` imports Veil, the requirements its links need, and from Kukw what Kukw provides for writing specs.
  A spec does not import the implementation it models: the implementation follows the model, not the other way round.
* The implementation and the tests of the project do not depend on the formal package.
  They live where the language of the project puts them, and link to the requirements with trace links ([#11](https://github.com/Double-oxygeN/kukw/issues/11), [#17](https://github.com/Double-oxygeN/kukw/issues/17)), not by importing them.

<a id="location"></a>

### Location

* The formal package is in `formal/`.
  Making the directory configurable in a file `kukw.config.toml` at the root of the project, with `formal/` as the default, is planned in [#28](https://github.com/Double-oxygeN/kukw/issues/28).
  The names and the layout inside the directory stay fixed.
* `.kukw/` is the directory at the root of the project where Kukw keeps its local working state and cache, as described in the [terminology](../vision.md#terminology).
  It is ignored by git, and nothing tracked is stored in it.

### This repository

This repository follows the same layout. Kukw is the project, and its implementation is written in Lean.

| Path | Holds |
| --- | --- |
| `formal/` | Kukw's own formal package, as described above. |
| `lakefile.toml`, `Kukw.lean`, `Kukw/` | The Lake package `kukw` with the library `Kukw`, the implementation of Kukw, which projects that depend on Kukw use. |
| `Main.lean` | The executable `kukw`. |
| `KukwTest/` | The tests, run by `lake test`. A module tests the module of `Kukw/` of the same name. The executable is tested by CI running it. |
| `scripts/` | Scripts that CI runs. |
| `docs/` | The vision and the decision records. |
| `.github/` | Issue and pull request templates and the CI workflows. |
| `.kukw/` | Local working state and cache of Kukw. Ignored by git. |

* The formal package requires the package `kukw` with `path = ".."`, as another project requires Kukw from its repository.
  It shares the dependencies of the root package (`packagesDir = "../.lake/packages"`), so that Veil and the other dependencies are fetched and built once.
  Its `lean-toolchain` and the revisions in its `lake-manifest.json` are the same as those of the root package.
* Every Lean file of the root package uses Lean's module system too, because the formal package imports `Kukw.Requirement`, and so that one set of rules applies to the whole repository.
* The package `kukw` does not require the formal package, so the library `Kukw` cannot import Kukw's own requirements or specs, and projects that depend on Kukw never build them.
* This replaces the location of Kukw's own requirements decided in [decision 0002](0002-write-requirements-as-lean-declarations.md) under "How this repository uses the format": the library `KukwRequirements` becomes the library `Requirements` of `formal/`.

### Consequences

* Good, because Kukw and every other target project have the same layout, so developing Kukw exercises what other projects do.
* Good, because the layout is the same for a project in any language, and Kukw finds the requirements and specs of a project without a configuration.
* Good, because Lake keeps the implementation independent of the requirements and specs: the implementation package does not require the formal package.
* Good, because requirements stay free of Veil, so they can be built without building Veil.
* Good, because every spec, model check and proof is built by CI, model checks run compiled, and the results of the SMT solver are checked by Lean, not trusted.
* Good, because a Veil model and its checks stay in one block, as Veil expects, and a counterexample or a failed proof is reported next to the model.
* Bad, because this repository has two Lake packages: CI builds both, and the toolchain and the dependency revisions of the formal package have to be kept in step with those of the root package.
* Bad, because the Lean code and tests of Kukw cannot import Kukw's own requirements, so they link to them with trace links, as the code of any other project does.
* Bad, because the build takes longer with every spec, since model checks and proofs run on every build of a changed spec module, and reconstructing proofs is slower than trusting the solver.
* Bad, because the module system adds rules to every Lean file: what other modules use is marked `public`, code that runs while elaborating is marked `meta`, and tests that evaluate code with `#guard` or `run_cmd` also import what they test with `meta import`.
* Bad, because the model check and the proof of a spec are not separate files, so the traceability table of a pull request points to declarations or commands inside the spec module, not to files of their own.
* Bad, because a `sorry` or an axiom that a tactic or a command adds is not found by the source-text check, and a spec module could still set the options above itself, to trust the solver or to turn failed checks into info messages. Both are checked in review; checking for added `sorry`s and axioms in CI is planned in [#26](https://github.com/Double-oxygeN/kukw/issues/26).
* Neutral, because the fixed module names `Requirements` and `Specs` must be unique among the packages of a build. No dependency of Kukw has modules of these names at the time of writing.

### Confirmation

CI builds the formal package of this repository with `veil.smt.trust` set to `false` and `veil.violationIsError` set to `true`, so a spec whose model check fails, or whose proof Lean does not accept, fails CI.
The toolchain check compares the `lean-toolchain` and the dependency revisions of the formal package with those of the root package.
The tests in `KukwTest/Requirement.lean` check that the declarations made by the requirement commands are public, with their values exposed.
Review checks that new files are placed, import and use the module system as described above.

## Pros and Cons of the Options

### A Lean package of its own in `formal/`, with a fixed layout inside

The layout described in [Decision Outcome](#decision-outcome).

* Good, because it is the same for a project in any language, Kukw included.
* Good, because Lake enforces that the implementation does not depend on the requirements and specs.
* Good, because Kukw finds the requirements and specs by fixed names.
* Bad, because a project written in Lean has two Lake packages.

### Libraries in the Lean package of the project (`<Project>Requirements`, `<Project>Specs`)

```text
lakefile.toml        (libraries <Project>, <Project>Requirements, <Project>Specs)
<Project>Requirements/Core.lean
<Project>Specs/RequirementRegistry.lean
```

* Good, because a project written in Lean has one Lake package.
* Bad, because a project in another language has no Lean package for its implementation and needs a package of its own anyway, so Kukw, written in Lean, would be laid out differently from most projects.
* Bad, because nothing but review keeps the implementation from importing the requirements and specs.
* Bad, because the names of the libraries differ between projects.

### Any location and layout, declared in a configuration file

* Good, because an existing project can keep requirements and specs wherever it likes.
* Bad, because there is no common layout for tools, documents and agents to rely on, and Kukw has to read the configuration before it can find anything.
* Bad, because the configuration file does not exist yet.

### Further choices

* **Name of the directory.** `kukw/` was also considered. It was not chosen, because it would clash with `Kukw/` on file systems that ignore case, such as the default ones of macOS and Windows, and it is easily confused with `.kukw/`.
* **Module names.** Names with the name of the project, such as `KukwRequirements`, were also considered, so that they are unique across packages.
  Fixed names were chosen, so that Kukw finds them in every project without a configuration.
* **Naming spec modules.** Naming them after the requirement area, such as `Specs/<Area>/…`, was also considered, so that specs are found the same way as requirements.
  It was not chosen, because one model may serve requirements of several areas, and the area would then need a rule of its own.
* **Specs, model checks and proofs in separate libraries.** Libraries for each step of the cycle, such as `Specs`, `ModelChecks` and `Proofs`, were also considered, so that each step has its own files.
  They were not chosen, because Veil writes the checks of a model inside its `veil module … end` block, and neither Veil nor its examples split them into other modules.
* **Specs inside `Requirements`.** Keeping a spec next to its requirements was also considered.
  It was not chosen, because `Requirements` would then depend on Veil, and a model that serves requirements of several areas would have no natural place.
* **Running the specs outside the default build.** Leaving `Specs` out of the default targets and checking it in a separate step was also considered, to keep the build fast.
  It was not chosen, because every spec, model check and proof has to be checked on every change.
* **Specs without the module system.** Writing specs, and so the requirements they import, without the module system was also considered, to keep the files simpler.
  It was not chosen, because Veil then runs model checks in its slower interpreter and warns on every build.
* **Where the options are set.** Setting `veil.smt.trust` and `veil.violationIsError` in each spec module was also considered.
  Setting them for the library was chosen, so that a new spec cannot forget them.
* **Dependencies of the formal package in this repository.** Letting the formal package fetch and build its own copy of the dependencies was also considered, as a separate project would.
  Sharing them with the root package was chosen, because the two packages use the same revisions and building Veil twice doubles the build time.

## More Information

This record does not cover proofs that relate an implementation to a spec, such as a proof that the implementation in `Kukw/` refines a model.
Where they live is decided when a requirement needs one, in a new decision record.

The library `Kukw` imports Veil through `Kukw.VeilCheck` only so that building `Kukw` also builds Veil.
The formal package gets Veil through its dependency on the package `kukw`, so whether this module is still needed is left to a separate change.
