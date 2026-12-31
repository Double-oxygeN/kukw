#!/usr/bin/env python3
"""Tests of the command `kukw next-id`, run as a user runs it.

Each case writes a fictional project to a temporary directory, with a formal
base in `formal/` that has requirement areas of its own, and runs the built
`kukw next-id` at the root of the project. The root of a project is usually not
a Lake package, so the cases run the built program; one case runs it with
`lake exe` in Kukw's own package, as README runs it in this repository. So the
tests do not depend on Kukw's own requirements in `formal/`, and they can be
run again and again: nothing is written into the repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does, so the dependencies are
not fetched again. The tests build the command `.lake/build/bin/kukw` before
the cases, so that they test the current sources.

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
KUKW = ROOT / ".lake" / "build" / "bin" / "kukw"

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
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

/-- The system shall do another thing. -/
requirement FIX_002 where
  title := "Two"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"

/-- Withdrawn in the fixture: its number is the highest of the area. -/
withdrawn_id FIX_005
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


def clean_env() -> dict[str, str]:
    """The environment without the search path and the toolchain of a Lake that runs the tests, and without GitHub's variables."""
    return {
        k: v
        for k, v in os.environ.items()
        if k not in ("LEAN_PATH", "ELAN_TOOLCHAIN") and not k.startswith("GITHUB_")
    }


def lean_version() -> str:
    """The Lean version that `kukw` is built with: that of the toolchain of the repository, such as `4.35.0` for `leanprover/lean4:v4.35.0`."""
    return (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().rsplit(":v", 1)[1]


def write_header(olean: Path, version: str, githash: str) -> None:
    """Rewrite the Lean version and the commit in the header of the `.olean` file `olean`, as if another Lean had built it.

    The header has the version in the 33 bytes from byte 7 and the commit in the
    40 bytes from byte 40, each padded with zero bytes. The file is replaced, not
    written in place, so that a file that Lake shares with a cache is not changed.
    """
    data = bytearray(olean.read_bytes())
    data[7:40] = version.encode().ljust(33, b"\0")
    data[40:80] = githash.encode().ljust(40, b"\0")
    olean.unlink()
    olean.write_bytes(bytes(data))


def setUpModule() -> None:
    result = subprocess.run(["lake", "build", "kukw"], cwd=ROOT, env=clean_env(), capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"lake build kukw failed:\n{result.stdout}{result.stderr}")


NOT_BUILT = "kukw next-id: the formal base in formal/ is not built\nRun `lake build` in formal/ first.\n"


class NextIdTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.package = self.project / "formal"
        self.package.mkdir()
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
        # Resolve the dependencies, so that the cases do not depend on whether
        # they are resolved. This builds no module of the fixture.
        self.lake("env", "true")

    def lake(self, *args: str) -> subprocess.CompletedProcess[str]:
        """Run Lake in the fixture package and fail the case if it fails."""
        result = self.run_lake(*args)
        self.assertEqual(result.returncode, 0, f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")
        return result

    def run_lake(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run(["lake", *args], cwd=self.package, capture_output=True, text=True, env=clean_env())

    def next_id(self, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
        """Run `kukw next-id args` in `cwd`, by default at the root of the project."""
        return subprocess.run(
            [str(KUKW), "next-id", *args], cwd=cwd or self.project, capture_output=True, text=True, env=clean_env()
        )

    @property
    def lib(self) -> Path:
        """The directory where the build of the fixture package writes its `.olean` files."""
        return self.package / ".lake" / "build" / "lib" / "lean"

    def build(self) -> None:
        self.lake("build", "Requirements")

    def assert_prints(self, area: str, expected: str) -> None:
        """`kukw next-id area` prints `expected` alone on one line and exits with status 0."""
        result = self.next_id(area)
        self.assertEqual((result.returncode, result.stdout), (0, expected + "\n"), result.stderr)

    def assert_fails(self, args: list[str], message: str, cwd: Path | None = None) -> None:
        """`kukw next-id args`, run in `cwd`, exits with status 1, prints nothing on standard output, and `message` on standard error."""
        result = self.next_id(*args, cwd=cwd)
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn(message, result.stderr)

    def assert_fails_with(self, args: list[str], stderr: str) -> None:
        """`kukw next-id args` exits with status 1, prints nothing on standard output, and `stderr` alone on standard error."""
        result = self.next_id(*args)
        self.assertEqual((result.returncode, result.stdout, result.stderr), (1, "", stderr))

    # kukw: tests PROJ_003.reads_last_build, PROJ_003.not_built
    def test_does_not_build(self) -> None:
        olean = self.lib / "Requirements.olean"
        self.assert_fails_with(["FIX"], NOT_BUILT)
        self.assertFalse(olean.exists())
        # The path checked above is where the build writes the module.
        self.build()
        self.assertTrue(olean.exists())

    # kukw: tests PROJ_003.not_built
    def test_a_module_that_the_root_module_imports_is_not_built(self) -> None:
        self.build()
        (self.lib / "Requirements" / "Empty.olean").unlink()
        self.assert_fails_with(["FIX"], NOT_BUILT)

    # kukw: tests PROJ_003.lean_version
    def test_built_with_another_lean_version(self) -> None:
        self.build()
        olean = self.lib / "Requirements" / "Fix.olean"
        cases = [
            ("4.0.0", "0" * 40, ["Lean 4.0.0"]),
            # The same version from another commit of Lean: both commits are named.
            (lean_version(), "0" * 40, [f"Lean {lean_version()} (commit {'0' * 40})"]),
        ]
        for version, githash, theirs in cases:
            with self.subTest(version=version, githash=githash):
                write_header(olean, version, githash)
                result = self.next_id("FIX")
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertIn(f"kukw was built with Lean {lean_version()}", result.stderr)
                for name in theirs:
                    self.assertIn(name, result.stderr)
                self.assertIn("must match", result.stderr)

    # kukw: tests REQ_001.prints_id, REQ_001.shows_next, REQ_001.fresh; checks RequirementIds.next_id_above_used, RequirementIds.next_id_least, RequirementIds.next_id_unused
    def test_counts_withdrawn_ids_and_does_not_fill_gaps(self) -> None:
        self.build()
        self.assert_prints("FIX", "FIX_006")

    # kukw: tests REQ_001.shows_next; checks RequirementIdText.idText_nextNumber_nil
    def test_area_without_requirements(self) -> None:
        self.build()
        self.assert_prints("EMPTY", "EMPTY_001")

    # kukw: tests REQ_001.undeclared_error; checks RequirementIds.next_id_in_declared_area
    def test_area_not_declared(self) -> None:
        self.build()
        for area in ["NOPE", "fix", ""]:
            with self.subTest(area=area):
                self.assert_fails([area], "not declared")

    # kukw: tests REQ_001.undeclared_no_id, REQ_001.undeclared_error; checks RequirementIds.next_id_in_declared_area
    def test_area_in_a_module_that_the_root_module_does_not_import(self) -> None:
        self.build()
        self.assertTrue((self.package / ".lake" / "build" / "lib" / "lean" / "Requirements" / "Hidden.olean").exists())
        self.assert_fails(["HIDDEN"], "not declared")

    # kukw: tests PROJ_003.reads_last_build, REQ_001.shows_next; checks RequirementIds.next_id_above_used, RequirementIds.next_id_least
    def test_reads_the_last_build(self) -> None:
        self.build()
        with (self.package / "Requirements" / "Fix.lean").open("a", encoding="utf-8") as file:
            file.write("\n/-- Withdrawn after the build. -/\nwithdrawn_id FIX_009\n")
        self.assert_prints("FIX", "FIX_006")
        self.build()
        self.assert_prints("FIX", "FIX_010")

    # The specs have no build, and `kukw next-id` neither reads them nor says so.
    # kukw: tests REQ_001.reads_requirements
    def test_does_not_read_the_specs(self) -> None:
        self.build()
        (self.package / "Specs.lean").write_text("module\n", encoding="utf-8")
        self.assertFalse((self.lib / "Specs.olean").exists())
        self.assert_prints("FIX", "FIX_006")

    # kukw: tests REQ_001.prints_id
    def test_run_by_lake_exe_in_another_package(self) -> None:
        # As README runs it in this repository: `lake exe` in the package of
        # Kukw passes on its own search path and toolchain. The fixture project
        # has no `lean-toolchain` at its root, so the toolchain of the
        # repository is named, as elan would pick it at the root of the
        # repository.
        self.build()
        toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
        result = subprocess.run(
            ["lake", "-d", str(ROOT), "exe", "kukw", "next-id", "FIX"],
            cwd=self.project, capture_output=True, text=True, env={**clean_env(), "ELAN_TOOLCHAIN": toolchain},
        )
        self.assertEqual((result.returncode, result.stdout), (0, "FIX_006\n"), result.stderr)

    # kukw: tests PROJ_001.no_default_base
    def test_not_at_the_root_of_a_project(self) -> None:
        self.build()
        src = self.project / "src"
        src.mkdir()
        for cwd in [self.package, self.package / "Requirements", src]:
            with self.subTest(cwd=cwd):
                self.assert_fails(["FIX"], "Run it at the root of the project.", cwd=cwd)

    def test_usage(self) -> None:
        for args in [[], ["FIX", "EMPTY"]]:
            with self.subTest(args=args):
                self.assert_fails(args, "usage: kukw")


if __name__ == "__main__":
    unittest.main()
