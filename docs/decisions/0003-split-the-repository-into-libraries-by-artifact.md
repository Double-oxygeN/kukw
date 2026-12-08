---
status: proposed
date: 2026-12-08
---

# Split the repository into Lean libraries by kind of artifact

## Context and Problem Statement

The Kukw cycle produces requirements, specs, model checks, proofs, implementations and tests (see [docs/vision.md](../vision.md#the-kukw-cycle)).
[Decision 0002](0002-write-requirements-as-lean-declarations.md) places Kukw's own clarified requirements in the library `KukwRequirements`, separate from the library `Kukw`, so that projects that depend on Kukw do not receive Kukw's own requirements.
It leaves the rest of the directory layout of this repository to [#21](https://github.com/Double-oxygeN/kukw/issues/21), together with the role of `.kukw/`.

The package has these parts at the time of writing:

* the library `Kukw`, the implementation, which imports Veil only so that building it also builds Veil;
* the executable `kukw`, whose root module is `Main`;
* the library `KukwRequirements`, which holds no requirement yet;
* the library `KukwTest`, the test driver, whose modules test the modules of `Kukw` of the same name.

None of their files uses Lean's module system at the time of writing.

A spec of Kukw is a Veil model of a part of Kukw, together with the properties that formalize its requirements.
Veil checks a model and proves its properties with commands written in the same `veil module … end` block as the model: `#model_check` and `sat trace` or `unsat trace` for model checking, and `#check_invariants` and `prove_veil_invariant_goal` for proofs.
All of them run when the module is built.
Veil runs `#model_check` compiled only in a file that uses Lean's module system (it starts with `module`), and falls back to a slower interpreter with a warning otherwise.
A file that uses the module system can import only files that use it too.
By default, `#check_invariants` trusts the results of the SMT solver and closes the goals it sends there with a `sorry`, which the source-text check for `sorry` does not see.

Where do specs, model checks, proofs, implementations and tests live in this repository, how are the Lean libraries of the package split along them, and what is `.kukw/` in this repository?

## Decision Drivers

* Projects that depend on Kukw do not receive Kukw's own requirements or specs.
* Every artifact can link to the requirement it serves (principle 5 of the vision), so it can import the requirements where a link needs it.
* The tools are used the way they are meant to be: a Veil model and its checks stay together, and model checks run compiled.
* CI checks every spec, model check and proof on every change, and a proof is not counted unless Lean checked it.
* A reader can tell from the path of a file which kind of artifact it is.

## Considered Options

* One library for each kind of artifact, with specs, model checks and proofs together
* Specs inside `KukwRequirements`
* One library for each step of the cycle (specs, model checks and proofs apart)

## Decision Outcome

Chosen option: "One library for each kind of artifact, with specs, model checks and proofs together", because it keeps Kukw's own requirements and specs out of the library `Kukw`, keeps `KukwRequirements` free of Veil, and writes Veil models and their checks the way Veil expects.

This record decides the layout of this repository only. The layout of other target projects is not fixed by it.

### Libraries and directories

| Path | Library or target | Holds |
| --- | --- | --- |
| `KukwRequirements.lean`, `KukwRequirements/` | `KukwRequirements` | Kukw's own clarified requirements, one module per requirement area ([decision 0002](0002-write-requirements-as-lean-declarations.md)). |
| `KukwSpecs.lean`, `KukwSpecs/` | `KukwSpecs` | Kukw's own specs: Veil models, their properties, their model checks and the proofs of their properties. |
| `Kukw.lean`, `Kukw/` | `Kukw` | The implementation of Kukw, which projects that depend on Kukw use. |
| `Main.lean` | `kukw` | The executable. |
| `KukwTest/` | `KukwTest` | The tests, run by `lake test`. |
| `scripts/` | | Scripts that CI runs. |
| `docs/` | | The vision and the decision records. |
| `.github/` | | Issue and pull request templates and the CI workflows. |
| `.kukw/` | | Local working state and cache of Kukw. Ignored by git. |

`KukwSpecs` is a default target of the package, as `KukwRequirements` is, and it builds every module in `KukwSpecs/`, also one that its root module does not import yet.
So `lake build`, and CI with it, runs every model check and every proof.

### Lean's module system

* Every Lean file of the package uses Lean's module system: it starts with `module`.
  Specs need it so that Veil runs their model checks compiled, and the files that specs import, such as the requirements and `Kukw.Requirement`, therefore need it too.
  The other files use it as well, so that one set of rules applies to the whole package.
* The `requirement_area` and `requirement` commands make public declarations with their values exposed, so that specs and other modules can refer to them and read them.
  A requirement area module imports `Kukw.Requirement` with `public import`.
  The commands keep working in files that do not use the module system, so other target projects are not required to use it.
* A spec module imports Veil with `public import Veil`.

### Specs, model checks and proofs

* Each module in `KukwSpecs/` holds one Veil model of a part of Kukw, such as a component or a protocol, together with its properties, its model checks and the proofs of its properties, in one `veil module … end` block.
  A module is named after what it models, such as `KukwSpecs/RequirementRegistry.lean`, not after a requirement area, because one model may serve requirements of several areas.
* The root module `KukwSpecs.lean` imports every spec module.
* The library `KukwSpecs` sets the option `veil.smt.trust` to `false` for all its modules, so that Veil reconstructs a Lean proof from every result of the SMT solver instead of trusting it.
  It also sets `veil.violationIsError` to `true`, Veil's default, so that a failed model check or proof is an error, not an info message, and fails the build.
  A spec does not change either option.
  A goal that cannot be reconstructed is proved by hand with `prove_veil_invariant_goal`, or left as a `sorry` that is tracked as described in the [rules for specs and proofs](../../CONTRIBUTING.md#rules-for-specs-and-proofs).
  This follows the maintainer's definition of the formal level "proved": a proof that is complete without trusting an SMT solver and without any axiom other than Lean's standard ones (`propext`, `Classical.choice`, `Quot.sound`).
* How a spec, a model check or a proof links to the requirement it serves is decided in [#11](https://github.com/Double-oxygeN/kukw/issues/11).

### Implementation and tests

* The implementation stays in `Kukw/`, and the executable in `Main.lean`.
* A module of `KukwTest/` tests the module of `Kukw/` of the same name, such as `KukwTest/Version.lean` for `Kukw/Version.lean`.
  The executable is tested by CI running it.

### Imports between the libraries

```mermaid
flowchart BT
    veil["Veil"]
    kukw["Kukw"]
    exe["kukw (Main)"]
    req["KukwRequirements"]
    specs["KukwSpecs"]
    test["KukwTest"]

    kukw --> veil
    exe --> kukw
    req --> kukw
    specs --> veil
    specs --> kukw
    specs --> req
    test --> kukw
    test --> req
    test --> specs
```

An arrow points from a library to a library it may import.

* `Kukw` and the executable import neither `KukwRequirements` nor `KukwSpecs` nor `KukwTest`, so that projects that depend on Kukw receive none of them.
* `KukwRequirements` imports from `Kukw` only the commands that declare requirements, and no Veil, so that requirements are built without Veil.
* `KukwSpecs` imports Veil, the requirements its links need, and from `Kukw` only what Kukw provides for writing specs, such as the commands for trace links decided in [#11](https://github.com/Double-oxygeN/kukw/issues/11).
  A spec does not import the implementation it models: the implementation follows the model, not the other way round.
* `KukwTest` may import every library, because nothing depends on it.

### `.kukw/`

* `.kukw/` is the directory at the root of the repository where Kukw keeps its local working state and cache, as described in the [terminology](../vision.md#terminology).
* It is ignored by git. Nothing tracked is stored in it: requirements, specs and everything else that is reviewed live in the libraries above.

### Consequences

* Good, because projects that depend on Kukw receive only the library `Kukw`, without Kukw's own requirements and specs.
* Good, because requirements stay free of Veil, so they can be built without building Veil.
* Good, because every spec, model check and proof is built by `lake build` and by CI, and model checks run compiled.
* Good, because a Veil model and its checks stay in one block, as Veil expects, and a counterexample or a failed proof is reported next to the model.
* Good, because the results of the SMT solver are checked by Lean, not trusted.
* Good, because the path of a file shows which kind of artifact it is.
* Bad, because the build of the package takes longer with every spec, since model checks and proofs run on every build of a changed spec module, and reconstructing proofs is slower than trusting the solver.
* Bad, because the module system adds rules to every Lean file: what other modules use is marked `public`, code that runs while elaborating is marked `meta`, and tests that evaluate code with `#guard` or `run_cmd` also import what they test with `meta import`.
* Bad, because the model check and the proof of a spec are not separate files, so the traceability table of a pull request points to declarations or commands inside the spec module, not to files of their own.
* Neutral, because the import rules are checked by review only.
* Bad, because a `sorry` or an axiom that a tactic or a command adds is not found by the source-text check, and a spec module could still set the options above itself, to trust the solver or to turn failed checks into info messages. Both are checked in review; checking for added `sorry`s and axioms in CI is planned in [#26](https://github.com/Double-oxygeN/kukw/issues/26).

### Confirmation

CI builds every module of `KukwSpecs` with `veil.smt.trust` set to `false` and `veil.violationIsError` set to `true`, so a spec whose model check fails, or whose proof Lean does not accept, fails CI.
The tests in `KukwTest/Requirement.lean` check that the declarations made by the requirement commands are public, with their values exposed.
Review checks that new files are placed, import and use the module system as described above.

## Pros and Cons of the Options

### One library for each kind of artifact, with specs, model checks and proofs together

The layout described in [Decision Outcome](#decision-outcome).

* Good, because each library has one kind of artifact, and the import rules follow from what may reach projects that depend on Kukw.
* Good, because Veil models and their checks are written as Veil expects.
* Bad, because model checks and proofs are not separate files.

### Specs inside `KukwRequirements`

```text
KukwRequirements/Core.lean
KukwRequirements/Core/RequirementRegistry.lean
```

* Good, because a requirement and its spec are next to each other.
* Bad, because the library `KukwRequirements` then depends on Veil, so building the requirements needs a build of Veil.
* Bad, because a model that serves requirements of several areas has no natural place.

### One library for each step of the cycle (specs, model checks and proofs apart)

```text
KukwSpecs/RequirementRegistry.lean
KukwModelChecks/RequirementRegistry.lean
KukwProofs/RequirementRegistry.lean
```

* Good, because each step of the cycle has its own files, which match the columns of the traceability table.
* Bad, because Veil writes the checks of a model inside its `veil module … end` block, and neither Veil nor its examples split them into other modules, so it is not known whether this works with Veil.
* Bad, because a counterexample or a failed proof is reported away from the model it concerns.

### Further choices

* **Naming spec modules.** Naming them after the requirement area, such as `KukwSpecs/<Area>/…`, was also considered, so that specs are found the same way as requirements.
  It was not chosen, because one model may serve requirements of several areas, and the area would then need a rule of its own.
* **Name of the spec library.** `KukwSpecs` is plural like `KukwRequirements`, and it starts with `Kukw`, because Lean module names must be unique across all packages of a build.
* **Running the specs outside the default build.** Leaving `KukwSpecs` out of the default targets and checking it in a separate CI step was also considered, to keep `lake build` fast.
  It was not chosen, because every spec, model check and proof has to be checked on every change.
* **Specs without the module system.** Writing specs, and so everything they import, without the module system was also considered, to keep the files simpler.
  It was not chosen, because Veil then runs model checks in its slower interpreter and warns on every build.
* **Where the options are set.** Setting `veil.smt.trust` and `veil.violationIsError` in each spec module was also considered.
  Setting them for the library was chosen, so that a new spec cannot forget them.

## More Information

This record does not cover proofs that relate the implementation in `Kukw/` to a spec, such as a proof that the implementation refines a model.
Where they live is decided when a requirement needs one, in a new decision record.

The library `Kukw` imports Veil through `Kukw.VeilCheck` only to build Veil.
Once `KukwSpecs` imports Veil, this may no longer be needed; that is left to a separate change.
