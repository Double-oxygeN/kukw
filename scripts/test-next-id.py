#!/usr/bin/env python3
"""Tests of the command `kukw next-id`, run as a user runs it.

Each case writes a fictional formal package to a temporary directory, with
requirement areas of its own, and runs `lake exe kukw next-id` in it. So the
tests do not depend on Kukw's own requirements in `formal/`, and they can be
run again and again: nothing is written into the repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does, so the dependencies are
not fetched again. Build the repository first (`lake build`).

The fixture declares:

- the area `FIX`, with `FIX_001` and `FIX_002` declared and `FIX_005` withdrawn,
- the area `EMPTY`, without requirements,
- the area `HIDDEN`, in a module that the root module `Requirements` does not
  import, so `kukw next-id` does not see it although the module is built.
"""

from __future__ import annotations

import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

LAKEFILE = """\
name = "fixture"
packagesDir = "{packages}"

[[require]]
name = "kukw"
path = "{root}"

[[lean_lib]]
name = "Requirements"
globs = ["Requirements", "Requirements.+"]
"""

MODULES = {
    "Requirements.lean": """\
module

public import Kukw.Requirement
public import Requirements.Fix
public import Requirements.Empty
""",
    "Requirements/Fix.lean": """\
module

public import Kukw.Requirement

/-- A fictional area with a gap and a withdrawal. -/
requirement_area FIX

/-- The system shall do one thing. -/
requirement FIX_001 where
  title := "One"
  formalLevel := .none

/-- The system shall do another thing. -/
requirement FIX_002 where
  title := "Two"
  formalLevel := .none

/-- Withdrawn in the fixture: its number is the highest of the area. -/
withdrawn_requirement FIX_005
""",
    "Requirements/Empty.lean": """\
module

public import Kukw.Requirement

/-- A fictional area without requirements. -/
requirement_area EMPTY
""",
    "Requirements/Hidden.lean": """\
module

public import Kukw.Requirement

/-- A fictional area in a module that the root module does not import. -/
requirement_area HIDDEN
""",
}


class NextIdTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.package = Path(tmp.name)
        (self.package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8"
        )
        (self.package / "lean-toolchain").write_text(
            (ROOT / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8"
        )
        for path, source in MODULES.items():
            file = self.package / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(source, encoding="utf-8")
        # Resolve the dependencies and build the command, so that the output of
        # Lake does not mix with the output of the cases. This builds no module
        # of the fixture.
        self.lake("exe", "kukw", "--version")

    def lake(self, *args: str) -> subprocess.CompletedProcess[str]:
        """Run Lake in the fixture package and fail the case if it fails."""
        result = self.run_lake(*args)
        self.assertEqual(result.returncode, 0, f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")
        return result

    def run_lake(self, *args: str) -> subprocess.CompletedProcess[str]:
        env = {k: v for k, v in os.environ.items() if k != "LEAN_PATH" and not k.startswith("GITHUB_")}
        return subprocess.run(["lake", *args], cwd=self.package, capture_output=True, text=True, env=env)

    def next_id(self, *args: str) -> subprocess.CompletedProcess[str]:
        return self.run_lake("exe", "kukw", "next-id", *args)

    def build(self) -> None:
        self.lake("build", "Requirements")

    def assert_prints(self, area: str, expected: str) -> None:
        """`kukw next-id area` prints `expected` alone on one line and exits with status 0."""
        result = self.next_id(area)
        self.assertEqual((result.returncode, result.stdout), (0, expected + "\n"), result.stderr)

    def assert_fails(self, args: list[str], message: str) -> None:
        """`kukw next-id args` exits with status 1, prints nothing on standard output, and `message` on standard error."""
        result = self.next_id(*args)
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn(message, result.stderr)

    # kukw: tests REQ_001
    def test_does_not_build(self) -> None:
        olean = self.package / ".lake" / "build" / "lib" / "lean" / "Requirements.olean"
        self.assert_fails(["FIX"], "cannot read the module Requirements")
        self.assertFalse(olean.exists())
        # The path checked above is where the build writes the module.
        self.build()
        self.assertTrue(olean.exists())

    # kukw: tests REQ_001, REQ_002
    def test_counts_withdrawn_ids_and_does_not_fill_gaps(self) -> None:
        self.build()
        self.assert_prints("FIX", "FIX_006")

    # kukw: tests REQ_001
    def test_area_without_requirements(self) -> None:
        self.build()
        self.assert_prints("EMPTY", "EMPTY_001")

    # kukw: tests REQ_001
    def test_area_not_declared(self) -> None:
        self.build()
        for area in ["NOPE", "fix", ""]:
            with self.subTest(area=area):
                self.assert_fails([area], "not declared")

    # kukw: tests REQ_001
    def test_area_in_a_module_that_the_root_module_does_not_import(self) -> None:
        self.build()
        self.assertTrue((self.package / ".lake" / "build" / "lib" / "lean" / "Requirements" / "Hidden.olean").exists())
        self.assert_fails(["HIDDEN"], "not declared")

    # kukw: tests REQ_001, REQ_002
    def test_reads_the_last_build(self) -> None:
        self.build()
        with (self.package / "Requirements" / "Fix.lean").open("a", encoding="utf-8") as file:
            file.write("\n/-- Withdrawn after the build. -/\nwithdrawn_requirement FIX_009\n")
        self.assert_prints("FIX", "FIX_006")
        self.build()
        self.assert_prints("FIX", "FIX_010")

    # kukw: tests REQ_001
    def test_usage(self) -> None:
        for args in [[], ["FIX", "EMPTY"]]:
            with self.subTest(args=args):
                self.assert_fails(args, "usage: kukw")


if __name__ == "__main__":
    unittest.main()
