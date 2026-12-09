#!/usr/bin/env python3
"""Runs every test of the scripts in `scripts/` in one run, as CI does.

The tests are the files named `test-*.py` or `*-test.py` in this directory, so
a new test file is run without changing this script. Each file is loaded as a
module of its own, with its module-level setup, such as building the `kukw`
command, and all their cases run in one suite. The exit status is 1 when a case
fails or a file cannot be loaded.

Usage: `python3 scripts/run-tests.py [-v]`
"""

from __future__ import annotations

import importlib.util
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent

# Loading the test files as modules writes no bytecode next to them.
sys.dont_write_bytecode = True


def test_files() -> list[Path]:
    """The test files in `scripts/`, sorted by name."""
    files = set(SCRIPTS.glob("test-*.py")) | set(SCRIPTS.glob("*-test.py"))
    return sorted(files)


def load(path: Path) -> unittest.TestSuite:
    """The cases of the test file `path`, loaded as a module whose name is derived from the file name."""
    name = "scripts_" + path.stem.replace("-", "_")
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    # unittest finds the module-level setup through `sys.modules`.
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return unittest.defaultTestLoader.loadTestsFromModule(module)


def main() -> int:
    verbosity = 2 if "-v" in sys.argv[1:] else 1
    suite = unittest.TestSuite()
    for path in test_files():
        print(f"Loading {path.relative_to(SCRIPTS.parent)}", file=sys.stderr)
        suite.addTests(load(path))
    result = unittest.TextTestRunner(verbosity=verbosity).run(suite)
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    sys.exit(main())
