#!/usr/bin/env python3
"""Tests of the command `kukw check-axioms`, run as a user runs it.

Each case writes a fictional project to a temporary directory, with a formal
base in `formal/` that has requirements and specs of its own, and runs the
built `kukw check-axioms` at the root of the project, as
`scripts/test-check-links.py` does for `kukw check-links`. Nothing is written
into the repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does. The tests build the
command `.lake/build/bin/kukw` before the cases, so that they test the current
sources.

The fixture declares `FIX_001`, to be proved, with the criterion `holds` marked
`formalized`, and a spec that links a theorem to it, so the check finds no
problem until a case adds one. It also has a library `Extra`, outside the
formal base, whose module `Extra` the module `Specs.Fix` imports, and whose
theorem uses `native_decide`.
"""

from __future__ import annotations

import os
import re
import shutil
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

SPECS_LIBS = """
[[lean_lib]]
name = "Specs"
globs = ["Specs", "Specs.+"]

[[lean_lib]]
name = "Extra"
"""

MODULES = {
    "Requirements.lean": """\
module

public import Kukw.Requirement
public import Requirements.Fix
""",
    "Requirements/Fix.lean": """\
module

public import Kukw.Requirement

/-- A fictional area. -/
requirement_area FIX

/-- The system shall hold. -/
requirement FIX_001 where
  title := "Hold"
  formalLevel := .proved
  acceptance
    /-- It holds. -/
    criterion holds formalized
      shall "do what it states"
""",
    "Specs.lean": """\
module

public import Specs.Fix
""",
    "Specs/Fix.lean": """\
module

public import Kukw.TraceLink
public import Requirements.Fix
public import Extra

public theorem holds : True := trivial
formalizes FIX_001.holds as True with holds
""",
    "Extra.lean": """\
module

public theorem extraFact : 2 + 2 = 4 := by native_decide
""",
}

# A theorem proved with `native_decide`, which adds an axiom of its own, such as
# `nativeFact._native.native_decide.ax_1_1`, a theorem that uses it, and a
# theorem with `sorry`, which is allowed outside the proofs of a requirement to
# be proved.
NATIVE = """
theorem nativeFact : 2 + 2 = 4 := by native_decide
theorem usesNativeFact : 2 + 2 = 4 := nativeFact
theorem withSorry : 1 = 1 := sorry
"""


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


NOT_BUILT = "kukw check-axioms: the formal base in formal/ is not built\nRun `lake build` in formal/ first.\n"

# The first line of the report.
CHECKED = re.compile(r"^Checked the axioms of ([0-9]+) declarations\.\n")

# The end of each line that reports a declaration with an axiom that is not allowed.
ALLOWED = "; only Lean's standard axioms and sorryAx are allowed"

# The line that reports the axiom that `native_decide` adds for `nativeFact`.
NATIVE_REPORTED = re.compile(
    r"^error: nativeFact uses native_decide, which adds the axiom nativeFact\._native\.native_decide\.ax_\S+"
    + re.escape(ALLOWED)
    + "$",
    re.MULTILINE,
)


class CheckAxiomsTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.package = self.project / "formal"
        self.package.mkdir()
        (self.package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT) + SPECS_LIBS, encoding="utf-8"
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
        result = subprocess.run(["lake", *args], cwd=self.package, capture_output=True, text=True, env=clean_env())
        self.assertEqual(result.returncode, 0, f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")
        return result

    def check_axioms(self, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
        """Run `kukw check-axioms args` in `cwd`, by default at the root of the project."""
        return subprocess.run(
            [str(KUKW), "check-axioms", *args], cwd=cwd or self.project, capture_output=True, text=True, env=clean_env()
        )

    @property
    def lib(self) -> Path:
        """The directory where the build of the fixture package writes its `.olean` files."""
        return self.package / ".lake" / "build" / "lib" / "lean"

    def build(self) -> None:
        self.lake("build", "Requirements", "Specs")

    def append(self, path: str, text: str) -> None:
        """Append `text` to the module `path` of the fixture."""
        with (self.package / path).open("a", encoding="utf-8") as file:
            file.write(text)

    def remove_specs(self) -> None:
        """Make the fixture a formal base with requirements and no specs yet: no library `Specs` and no files of it."""
        (self.package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8"
        )
        (self.package / "Specs.lean").unlink()
        shutil.rmtree(self.package / "Specs")

    def assert_passes(self) -> str:
        """`kukw check-axioms` exits with status 0, prints nothing on standard error, and a report that ends with `No problems found.`, which it returns."""
        result = self.check_axioms()
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertRegex(result.stdout, CHECKED)
        self.assertTrue(result.stdout.endswith("\nNo problems found.\n"), result.stdout)
        return result.stdout

    def assert_reports(self) -> str:
        """`kukw check-axioms` exits with status 1, prints nothing on standard error, and a report without `No problems found.`, which it returns."""
        result = self.check_axioms()
        self.assertEqual((result.returncode, result.stderr), (1, ""), result.stdout)
        self.assertRegex(result.stdout, CHECKED)
        self.assertNotIn("No problems found.", result.stdout)
        return result.stdout

    def assert_fails_with(self, stderr: str) -> None:
        """`kukw check-axioms` exits with status 1, prints nothing on standard output, and `stderr` alone on standard error."""
        result = self.check_axioms()
        self.assertEqual((result.returncode, result.stdout, result.stderr), (1, "", stderr))

    # kukw: tests CHECK_001.run_at_root, CHECK_001.report, CHECK_001.exit_status, CHECK_001.checked_declarations; checks DeclarationAxioms.isChecked_iff, DeclarationAxioms.reported_eq_nil_iff
    def test_no_problems(self) -> None:
        # The theorem of `Extra`, which is not in the formal base, is not checked.
        self.build()
        stdout = self.assert_passes()
        self.assertIn("FIX_001 is proved by theorem holds, without sorryAx.", stdout)
        self.assertNotIn("extraFact", stdout)

    # kukw: tests CHECK_001.allowed_axioms, CHECK_001.own_axioms, CHECK_001.report, CHECK_001.exit_status; checks DeclarationAxioms.mem_reported, DeclarationAxioms.mem_ownAxioms, DeclarationAxioms.allowed_iff
    def test_reports_an_axiom_that_is_not_allowed(self) -> None:
        self.append("Specs/Fix.lean", NATIVE)
        self.build()
        stdout = self.assert_reports()
        self.assertRegex(stdout, NATIVE_REPORTED)
        self.assertEqual(len(re.findall(r"^error: ", stdout, re.MULTILINE)), 1, stdout)
        self.assertNotIn("usesNativeFact", stdout)
        self.assertNotIn("withSorry", stdout)

    # kukw: tests CHECK_001.allowed_axioms, CHECK_001.report; checks DeclarationAxioms.mem_reported
    def test_reports_in_the_order_of_names(self) -> None:
        # An axiom of the project is reported as an axiom, and the lines are in
        # the order of the names that they start with.
        self.append("Specs/Fix.lean", NATIVE + "\naxiom projAx : 1 = 2\naxiom aAx : True\n")
        self.build()
        stdout = self.assert_reports()
        errors = re.findall(r"^error: .*$", stdout, re.MULTILINE)
        self.assertEqual(len(errors), 3, stdout)
        self.assertEqual(errors[0], f"error: aAx is an axiom{ALLOWED}")
        self.assertRegex(errors[1], NATIVE_REPORTED)
        self.assertEqual(errors[2], f"error: projAx is an axiom{ALLOWED}")

    # kukw: tests CHECK_001.own_axioms, CHECK_001.checked_declarations; checks DeclarationAxioms.mem_ownAxioms
    def test_reports_an_axiom_brought_in_from_outside_the_formal_base(self) -> None:
        # The theorem of `Extra` is not checked, so a checked theorem that uses
        # it brings in its axiom itself.
        self.append("Specs/Fix.lean", "\ntheorem usesExtraFact : 2 + 2 = 4 := extraFact\n")
        self.build()
        stdout = self.assert_reports()
        self.assertRegex(
            stdout,
            re.compile(
                r"^error: usesExtraFact depends on the axiom extraFact\._native\.native_decide\.ax_\S+ "
                r"\(from native_decide in extraFact\)" + re.escape(ALLOWED) + "$",
                re.MULTILINE,
            ),
        )
        self.assertEqual(len(re.findall(r"^error: ", stdout, re.MULTILINE)), 1, stdout)

    # kukw: tests CHECK_001.exit_status
    def test_reports_a_requirement_to_be_proved_without_a_complete_proof(self) -> None:
        source = self.package / "Specs" / "Fix.lean"
        source.write_text(
            source.read_text(encoding="utf-8").replace("True := trivial", "True := sorry"), encoding="utf-8"
        )
        self.build()
        stdout = self.assert_reports()
        self.assertIn("error: FIX_001 is to be proved, but its proof holds depends on sorryAx", stdout)

    # kukw: tests CHECK_001.run_at_root
    def test_reads_the_last_build(self) -> None:
        self.build()
        self.append("Specs/Fix.lean", NATIVE)
        self.assert_passes()
        self.build()
        self.assertRegex(self.assert_reports(), NATIVE_REPORTED)

    # kukw: tests CHECK_001.run_at_root, CHECK_001.not_built
    def test_does_not_build(self) -> None:
        olean = self.lib / "Specs.olean"
        self.assert_fails_with(NOT_BUILT)
        self.assertFalse(olean.exists())
        # The path checked above is where the build writes the module.
        self.build()
        self.assertTrue(olean.exists())

    # kukw: tests CHECK_001.not_built
    def test_a_root_module_is_not_built(self) -> None:
        self.lake("build", "Requirements")
        self.assertFalse((self.lib / "Specs.olean").exists())
        self.assert_fails_with(NOT_BUILT)

    # kukw: tests CHECK_001.without_specs, CHECK_001.checked_declarations; checks DeclarationAxioms.mem_checked
    def test_without_specs(self) -> None:
        self.remove_specs()
        self.lake("build", "Requirements")
        self.assert_passes()
        # The modules that the root module `Requirements` imports are checked.
        self.append("Requirements/Fix.lean", NATIVE)
        self.lake("build", "Requirements")
        self.assertRegex(self.assert_reports(), NATIVE_REPORTED)

    # kukw: tests CHECK_001.without_specs, CHECK_001.not_built
    def test_without_specs_not_built(self) -> None:
        self.remove_specs()
        self.assert_fails_with(NOT_BUILT)

    # kukw: tests CHECK_001.lean_version
    def test_built_with_another_lean_version(self) -> None:
        self.build()
        write_header(self.lib / "Specs" / "Fix.olean", "4.0.0", "0" * 40)
        result = self.check_axioms()
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn(f"kukw was built with Lean {lean_version()}", result.stderr)
        self.assertIn("Lean 4.0.0", result.stderr)
        self.assertIn("must match", result.stderr)

    # kukw: tests CHECK_001.run_at_root
    def test_not_at_the_root_of_a_project(self) -> None:
        self.build()
        for cwd in [self.package, self.package / "Specs"]:
            with self.subTest(cwd=cwd):
                result = self.check_axioms(cwd=cwd)
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertIn("Run it at the root of the project.", result.stderr)

    # kukw: tests CHECK_001.no_arguments
    def test_no_arguments(self) -> None:
        self.build()
        for args in [["Specs"], ["Requirements", "Specs"], ["Specs.Fix"]]:
            with self.subTest(args=args):
                result = self.check_axioms(*args)
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertIn("usage: kukw", result.stderr)
                self.assertIn("kukw check-axioms\n", result.stderr)


if __name__ == "__main__":
    unittest.main()
