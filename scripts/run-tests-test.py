#!/usr/bin/env python3
"""Tests for run-tests.py.

Each case copies the script to `scripts/` of a temporary directory, writes
fictional test files next to it, and runs it there. A fictional `lake`, found
before the real one, records how it is called and builds nothing.
"""

from __future__ import annotations

import os
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "run-tests.py"

HEAD = "import os, time, unittest\nfrom pathlib import Path\nROOT = Path(__file__).resolve().parent.parent\n"
MAIN = "if __name__ == '__main__':\n    unittest.main()\n"

PASSING = HEAD + """\
class Single(unittest.TestCase):
    def test_a(self): pass
    def test_b(self): pass
    @unittest.skip("not here")
    def test_c(self): pass
""" + MAIN

# Nine cases that share a setup, which records the process that runs it.
SHARED = HEAD + """\
class Shared(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        (ROOT / f"setup-{os.getpid()}").touch()
""" + "".join(f"    def test_{i}(self): pass\n" for i in range(9)) + MAIN

FAILING = HEAD + """\
class Mixed(unittest.TestCase):
    def test_good(self): pass
    def test_bad(self): self.fail("what went wrong")
    @classmethod
    def setUpClass(cls): pass
    @unittest.skip("not here")
    def test_skipped(self): pass
""" + MAIN

# Each case passes only while the other one runs.
MEETING = HEAD + """\
class Meeting(unittest.TestCase):
    def meet(self, own, other):
        (ROOT / own).touch()
        end = time.monotonic() + 30
        while not (ROOT / other).exists():
            self.assertLess(time.monotonic(), end, "the other case does not run")
            time.sleep(0.01)
    def test_a(self): self.meet("a", "b")
    def test_b(self): self.meet("b", "a")
""" + MAIN


class RunTestsTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        (self.root / "scripts").mkdir()
        shutil.copy(SCRIPT, self.root / "scripts")
        self.write_lake(0)

    def write_lake(self, status: int) -> None:
        """Write the fictional `lake`, which exits with `status`."""
        lake = self.root / "bin" / "lake"
        lake.parent.mkdir(exist_ok=True)
        lake.write_text(f'#!/bin/sh\necho "$@" >> "{self.root}/lake-calls"\necho "output of lake"\nexit {status}\n', encoding="utf-8")
        lake.chmod(0o755)

    def run_tests(self, *args: str, **files: str) -> subprocess.CompletedProcess[str]:
        """Run the script with `args` on the test files `test-<name>.py` with the contents `files`."""
        for name, source in files.items():
            (self.root / "scripts" / f"test-{name}.py").write_text(source, encoding="utf-8")
        env = {**os.environ, "PATH": f"{self.root / 'bin'}{os.pathsep}{os.environ['PATH']}"}
        return subprocess.run(
            [sys.executable, str(self.root / "scripts" / "run-tests.py"), *args], capture_output=True, text=True, env=env
        )

    def test_runs_every_case(self) -> None:
        result = self.run_tests(single=PASSING, shared=SHARED)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Running 12 cases in 6 processes", result.stderr)
        self.assertIn("Ran 12 of 12 cases", result.stderr)
        self.assertIn("1 skipped\nOK\n", result.stderr)
        self.assertEqual(len(list(self.root.glob("setup-*"))), 3)
        self.assertEqual((self.root / "lake-calls").read_text(encoding="utf-8"), "build Kukw kukw\n")

    def test_runs_cases_at_the_same_time(self) -> None:
        result = self.run_tests("-j", "2", meeting=MEETING)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_a_case_fails(self) -> None:
        result = self.run_tests(mixed=FAILING, single=PASSING)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("FAIL: test_bad", result.stderr)
        self.assertIn("what went wrong", result.stderr)
        self.assertIn("Ran 6 of 6 cases", result.stderr)
        self.assertIn("2 skipped\nFAILED", result.stderr)
        self.assertTrue(
            result.stderr.endswith("again:\n  python3 scripts/test-mixed.py Mixed.test_bad Mixed.test_good Mixed.test_skipped\n"),
            result.stderr,
        )

    def test_a_file_cannot_be_loaded(self) -> None:
        result = self.run_tests(broken="import no_such_module\n", single=PASSING)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("test-broken.py", result.stderr)
        self.assertIn("no_such_module", result.stderr)

    def test_no_test_file(self) -> None:
        result = self.run_tests()
        self.assertEqual((result.returncode, result.stderr), (1, f"no test file in {self.root / 'scripts'}\n"))

    def test_a_file_has_no_case(self) -> None:
        result = self.run_tests(empty=PASSING.replace("unittest.TestCase", "object"), single=PASSING)
        self.assertEqual((result.returncode, result.stderr), (1, "scripts/test-empty.py has no case\n"))

    # Python can color the last line of unittest, from which the skipped cases are counted.
    def test_colored_output(self) -> None:
        with unittest.mock.patch.dict(os.environ, {"FORCE_COLOR": "1"}):
            result = self.run_tests(single=PASSING)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("1 skipped\nOK\n", result.stderr)

    # A file that does not call `unittest.main` runs nothing, and exits with status 0.
    def test_a_process_runs_fewer_cases(self) -> None:
        result = self.run_tests(silent=SHARED.removesuffix(MAIN))
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("Ran 0 of 4 cases: Shared.test_0, Shared.test_1, Shared.test_2, Shared.test_3", result.stderr)
        self.assertIn("Ran 0 of 9 cases", result.stderr)

    def test_the_build_fails(self) -> None:
        self.write_lake(1)
        result = self.run_tests(single=PASSING)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stderr, "lake build Kukw kukw failed:\noutput of lake\n\n")

    def test_verbose(self) -> None:
        self.assertNotIn("test_a (__main__", self.run_tests(single=PASSING).stderr)
        self.assertIn("test_a (__main__", self.run_tests("-v").stderr)

    def test_wrong_number_of_jobs(self) -> None:
        for jobs in ("0", "-1", "x"):
            with self.subTest(jobs=jobs):
                result = self.run_tests("-j", jobs, single=PASSING)
                self.assertEqual(result.returncode, 2, result.stderr)


if __name__ == "__main__":
    unittest.main()
