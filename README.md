# Kukw Development Framework

**Kukw** (or Ḵ'úkw; the Tlingit name for the Great Grey Owl) is a framework that promotes development based on requirements analysis and formalized specifications.

With the support of AI agents, Kukw helps to clarify requirements by asking questions, formalize them, verify them with model checking ([Veil](https://github.com/verse-lab/veil)) and proofs (Lean 4), and derive implementations and tests in any target language from the verified specifications.
Kukw is developed with Kukw itself.

## Documentation

- [Vision](docs/vision.md): purpose, the Kukw cycle and principles
- [Roadmap](ROADMAP.md): v1.0 goal, goals of the current and the next milestone, and interim arrangements
- [Clarification](docs/clarification.md): the cases outside normal use that the clarification of a requirement goes through
- [The formal base](docs/formal-base.md): the form of the requirements and specs of a target project
- [Trace links](docs/trace-links.md): the trace link comments of the code of a target project
- [Contributing](CONTRIBUTING.md): development workflow and rules
- [Decision records](docs/decisions/) (MADR 4.0)
- [AGENTS.md](AGENTS.md): rules for AI agents

## Build

Kukw is a Lean 4 package built with Lake.

1. Install Lean through [elan](https://github.com/leanprover/elan). It installs the toolchain named in `lean-toolchain`.
2. Install `clang` and `libc++`, which the Veil dependency needs (see the [Veil build instructions](https://github.com/verse-lab/veil#build)).
3. Build and run:

   ```bash
   lake build
   lake exe kukw --version
   ```

4. Build Kukw's own formal base, its requirements and specs, which live in a Lean package of their own in `formal/` (see [docs/formal-base.md](docs/formal-base.md)). Building them runs their model checks and proofs:

   ```bash
   (cd formal && lake build)
   ```

   After building them, `kukw next-id`, run at the root of the repository, prints the ID to give to the next requirement of an area:

   ```bash
   lake exe kukw next-id REQ
   ```

   `kukw show-requirements` shows requirements for review, with their acceptance criteria, the specs, the implementation and the tests of each, and the links that are missing. Give it IDs, or `--all` for every requirement and every withdrawn ID:

   ```bash
   lake exe kukw show-requirements REQ_001
   ```

5. Run the tests and the checks that CI runs:

   ```bash
   lake test
   python3 scripts/run-tests.py
   lake exe kukw check-axioms
   lake exe kukw check-links
   ```

## License

Apache License, Version 2.0
