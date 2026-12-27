#!/usr/bin/env python3
"""Runs every test of the scripts in `scripts/` in parallel processes, as CI does.

The tests are the files named `test-*.py` or `*-test.py` in this directory, so
a new test file is run without changing this script. Each file is loaded to
find its cases, and run as a script with the names of some of them, several
processes at a time. So the cases of one file may run at the same time, and in
any order.

A case runs in a process of its own. A class with `setUpClass` prepares
something once for all of its cases, and every process prepares it again, so
the cases of such a class are run a few in each process.

The `kukw` command and the library `Kukw`, which the projects of the tests
import, are built once before the processes start, so that no two processes
build the same module of this repository at the same time.

A line is printed for each process that is done, with the whole output of one
that failed. The exit status is 1 when a case fails, there is no test file, a
file cannot be loaded or has no case, the build fails, or a process does not
run as many cases as it was given.

Usage: `python3 scripts/run-tests.py [-v] [-j JOBS]`

To run one file, one class or one case, run the file itself, for example
`python3 scripts/test-next-id.py NextIdTest.test_does_not_build`.
"""

from __future__ import annotations

import argparse
import importlib.util
import os
import re
import shlex
import subprocess
import sys
import time
import unittest
from collections.abc import Iterator
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent

# How many cases of a class with `setUpClass` one process runs.
SHARED_CASES = 4

# The lines that unittest ends its output with.
RAN = re.compile(r"^Ran ([0-9]+) tests? in ", re.MULTILINE)
SKIPPED = re.compile(r"^(?:OK|FAILED) \(.*\bskipped=([0-9]+)", re.MULTILINE)

# Loading the test files as modules writes no bytecode next to them.
sys.dont_write_bytecode = True


@dataclass(frozen=True)
class Unit:
    """The cases of the test file `path` that one process runs, each named `Class.method`."""

    path: Path
    cases: tuple[str, ...]

    def __str__(self) -> str:
        first, *others = self.cases
        more = f" and {len(others)} more" if others else ""
        return f"{self.path.relative_to(ROOT)} {first}{more}"

    def command(self) -> str:
        """The command that runs these cases again, at the root of the repository."""
        return shlex.join(["python3", str(self.path.relative_to(ROOT)), *self.cases])


@dataclass(frozen=True)
class Result:
    """What the process of a unit did."""

    status: int
    output: str
    seconds: float

    @property
    def ran(self) -> int:
        """The number of cases that ran, skipped ones included."""
        counts = RAN.findall(self.output)
        return int(counts[-1]) if counts else 0

    @property
    def skipped(self) -> int:
        counts = SKIPPED.findall(self.output)
        return int(counts[-1]) if counts else 0


def test_files() -> list[Path]:
    """The test files in `scripts/`, sorted by name."""
    files = set(SCRIPTS.glob("test-*.py")) | set(SCRIPTS.glob("*-test.py"))
    return sorted(files)


def cases_of(suite: unittest.TestSuite) -> Iterator[unittest.TestCase]:
    """The cases of `suite` and of the suites in it."""
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from cases_of(test)
        else:
            yield test


def load(path: Path) -> list[unittest.TestCase]:
    """The cases of the test file `path`, loaded as a module whose name is derived from the file name."""
    name = "scripts_" + path.stem.replace("-", "_")
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise ImportError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return list(cases_of(unittest.defaultTestLoader.loadTestsFromModule(module)))


def units_of(path: Path) -> list[Unit]:
    """The cases of the test file `path`, divided among processes."""
    classes: dict[type[unittest.TestCase], list[str]] = {}
    for case in load(path):
        # The id is the name of the module, which has no dot, the class and the method.
        classes.setdefault(type(case), []).append(case.id().split(".", 1)[1])
    units = []
    for cls, names in classes.items():
        shared = cls.setUpClass.__func__ is not unittest.TestCase.setUpClass.__func__
        size = SHARED_CASES if shared else 1
        units += [Unit(path, tuple(names[i : i + size])) for i in range(0, len(names), size)]
    return units


def build_error() -> str | None:
    """Build what the processes share, and return the output of the build if it fails."""
    # As in the tests: the variables of a Lake or a CI run around this one do not change the build.
    env = {
        k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "ELAN_TOOLCHAIN") and not k.startswith("GITHUB_")
    }
    result = subprocess.run(["lake", "build", "Kukw", "kukw"], cwd=ROOT, env=env, capture_output=True, text=True)
    return None if result.returncode == 0 else result.stdout + result.stderr


def run(unit: Unit, verbose: bool) -> Result:
    """Run the cases of `unit` in a process of its own."""
    start = time.monotonic()
    process = subprocess.run(
        [sys.executable, "-B", str(unit.path), *(["-v"] if verbose else []), *unit.cases],
        cwd=ROOT,
        # The patterns that read the output do not match colored lines.
        env={**os.environ, "PYTHON_COLORS": "0"},
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        encoding="utf-8",
        errors="replace",
    )
    return Result(process.returncode, process.stdout, time.monotonic() - start)


def log(line: str) -> None:
    print(line, file=sys.stderr, flush=True)


def run_all(units: list[Unit], jobs: int, verbose: bool) -> bool:
    """Run `units`, `jobs` at a time, print what they did, and return whether every case passed."""
    start = time.monotonic()
    failed: list[Unit] = []
    ran = skipped = 0
    with ThreadPoolExecutor(jobs) as executor:
        futures = {executor.submit(run, unit, verbose): unit for unit in units}
        try:
            for done, future in enumerate(as_completed(futures), start=1):
                unit, result = futures[future], future.result()
                ran += result.ran
                skipped += result.skipped
                passed = result.status == 0 and result.ran == len(unit.cases)
                log(f"[{done}/{len(units)}] {'ok' if passed else 'FAILED'} {unit} ({result.seconds:.1f}s)")
                if not passed:
                    failed.append(unit)
                if verbose or not passed:
                    log(result.output.rstrip())
                if result.ran != len(unit.cases):
                    log(f"Ran {result.ran} of {len(unit.cases)} cases: {', '.join(unit.cases)}")
        except BaseException:
            # Without this, an interrupt would first run every unit that is left.
            executor.shutdown(cancel_futures=True)
            raise
    log(f"\nRan {ran} of {sum(len(unit.cases) for unit in units)} cases in {time.monotonic() - start:.1f}s, {skipped} skipped")
    if failed:
        log("FAILED. To run the cases of the processes that failed again:")
        for unit in failed:
            log(f"  {unit.command()}")
    else:
        log("OK")
    return not failed


def positive(text: str) -> int:
    """The number of processes that `text` gives."""
    value = int(text)
    if value < 1:
        raise ValueError(text)
    return value


def main() -> int:
    parser = argparse.ArgumentParser(description="Runs every test of the scripts in scripts/ in parallel processes.")
    parser.add_argument("-v", "--verbose", action="store_true", help="print the output of every process, with each case")
    parser.add_argument(
        "-j",
        "--jobs",
        type=positive,
        default=os.cpu_count() or 1,
        help="how many processes run at a time (default: the number of cores, %(default)s)",
    )
    args = parser.parse_args()

    files = {path: units_of(path) for path in test_files()}
    if not files:
        log(f"no test file in {SCRIPTS}")
        return 1
    empty = [path for path, units in files.items() if not units]
    if empty:
        log("\n".join(f"{path.relative_to(ROOT)} has no case" for path in empty))
        return 1
    # The largest units first, so that no long one is left at the end.
    units = sorted((unit for units in files.values() for unit in units), key=lambda unit: -len(unit.cases))
    error = build_error()
    if error is not None:
        log(f"lake build Kukw kukw failed:\n{error}")
        return 1
    log(f"Running {sum(len(unit.cases) for unit in units)} cases in {len(units)} processes, {args.jobs} at a time")
    return 0 if run_all(units, args.jobs, args.verbose) else 1


if __name__ == "__main__":
    sys.exit(main())
