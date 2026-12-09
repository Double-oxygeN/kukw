#!/usr/bin/env python3
"""Tests for check-release-tag.py.

Each case runs the check with a tag and an output of `kukw --version`, and
compares its exit status and, for a mismatch, its error.
"""

from __future__ import annotations

import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "check-release-tag.py"


def run(*args: str) -> subprocess.CompletedProcess[str]:
    """Run the check with `args`."""
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        capture_output=True,
        text=True,
    )


class CheckReleaseTagTest(unittest.TestCase):
    def assert_rejected(self, tag: str, output: str, message: str) -> None:
        result = run(tag, output)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("::error::", result.stdout)
        self.assertIn(message, result.stdout)

    def test_matching_tag(self) -> None:
        result = run("v0.1.0", "kukw 0.1.0\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_multi_digit_parts(self) -> None:
        result = run("v10.20.300", "kukw 10.20.300")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_development_version(self) -> None:
        self.assert_rejected("v0.1.0", "kukw 0.1.0-dev", "expected 'kukw 0.1.0', got 'kukw 0.1.0-dev'")

    def test_other_version(self) -> None:
        self.assert_rejected("v0.2.0", "kukw 0.1.0", "expected 'kukw 0.2.0', got 'kukw 0.1.0'")

    def test_output_without_program_name(self) -> None:
        self.assert_rejected("v0.1.0", "0.1.0", "got '0.1.0'")

    def test_tag_without_v(self) -> None:
        self.assert_rejected("0.1.0", "kukw 0.1.0", "does not have the form vX.Y.Z")

    def test_tag_with_suffix(self) -> None:
        self.assert_rejected("v0.1.0-dev", "kukw 0.1.0-dev", "does not have the form vX.Y.Z")

    def test_tag_with_two_parts(self) -> None:
        self.assert_rejected("v0.1", "kukw 0.1", "does not have the form vX.Y.Z")

    def test_tag_with_leading_zero(self) -> None:
        self.assert_rejected("v0.01.0", "kukw 0.01.0", "does not have the form vX.Y.Z")

    def test_wrong_number_of_arguments(self) -> None:
        result = run("v0.1.0")
        self.assertEqual(result.returncode, 2)
        self.assertIn("usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
