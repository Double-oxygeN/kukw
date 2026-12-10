# Kukw Development Framework

**Kukw** (or Ḵ'úkw; the Tlingit name for the Great Grey Owl) is a framework that promotes development based on requirements analysis and formalized specifications.

With the support of AI agents, Kukw helps to clarify requirements by asking questions, formalize them, verify them with model checking ([Veil](https://github.com/verse-lab/veil)) and proofs (Lean 4), and derive implementations and tests in any target language from the verified specifications.
Kukw is developed with Kukw itself.

## Documentation

- [Vision](docs/vision.md): purpose, the Kukw cycle and principles
- [Roadmap](ROADMAP.md): v1.0 goal, current milestone and interim arrangements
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

4. Build Kukw's own formal base, its requirements and specs, which live in a Lean package of their own in `formal/` (see [decision 0003](docs/decisions/0003-keep-requirements-and-specs-in-a-formal-package.md) and [decision 0012](docs/decisions/0012-call-requirements-and-specs-the-formal-base-and-set-its-directory-in-kukw-config-toml.md)). Building them runs their model checks and proofs:

   ```bash
   (cd formal && lake build)
   ```

   After building them, `kukw next-id`, run at the root of the repository, prints the ID to give to the next requirement of an area:

   ```bash
   lake exe kukw next-id REQ
   ```

5. Run the tests and the checks that CI runs:

   ```bash
   lake test
   python3 scripts/run-tests.py
   scripts/check-toolchain.sh
   scripts/check-sorry-axiom.py
   lake exe kukw check-axioms Kukw Main $(git ls-files 'KukwTest/*.lean' | sed 's|/|.|g; s|\.lean$||')
   (cd formal && lake exe kukw check-axioms Requirements Specs $(git ls-files 'Requirements/*.lean' 'Specs/*.lean' | sed 's|/|.|g; s|\.lean$||'))
   lake exe kukw check-links
   ```

## License

Apache License, Version 2.0
