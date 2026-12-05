#!/usr/bin/env python3
"""Tests for check-sorry-axiom.py.

Each case writes a Lean fixture to a temporary directory, runs the check on it
with fixed Issue states, and compares the lines it reports. The fixtures are
never written into the repository, so they are not part of the real check.
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parent / "check-sorry-axiom.py"
ISSUES = {"1": "open", "2": "open", "3": "closed", "4": "pull_request"}


def run_check(source: str) -> tuple[int, list[int]]:
    """Return the exit code and the reported line numbers."""
    with tempfile.TemporaryDirectory() as tmp:
        lean = Path(tmp) / "Fixture.lean"
        lean.write_text(source, encoding="utf-8")
        states = Path(tmp) / "issues.json"
        states.write_text(json.dumps(ISSUES), encoding="utf-8")
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--issue-states", str(states), str(lean)],
            capture_output=True,
            text=True,
        )
    lines = [int(m.group(1)) for m in re.finditer(r"^::error file=[^,]*,line=(\d+)::", result.stdout, re.M)]
    return result.returncode, lines


class CheckSorryAxiomTest(unittest.TestCase):
    def assert_reports(self, source: str, lines: list[int]) -> None:
        code, reported = run_check(source)
        self.assertEqual(reported, lines)
        self.assertEqual(code, 1 if lines else 0)

    def test_untracked_sorry(self) -> None:
        self.assert_reports("theorem t : 1 = 1 := by\n  sorry\n", [2])

    def test_untracked_admit(self) -> None:
        self.assert_reports("theorem t : 1 = 1 := by\n  admit\n", [2])

    def test_tracked_on_same_line(self) -> None:
        self.assert_reports("theorem t : 1 = 1 := by\n  sorry -- TODO(#1): prove it\n", [])

    def test_tracked_on_line_above(self) -> None:
        self.assert_reports("theorem t : 1 = 1 := by\n  -- TODO(#1): prove it\n  admit\n", [])

    def test_tracked_in_block_comment_above(self) -> None:
        self.assert_reports("theorem t : 1 = 1 := by\n  /- TODO(#1) -/\n  sorry\n", [])

    def test_several_issues(self) -> None:
        self.assert_reports("def x : Nat := sorry -- TODO(#1, #2)\n", [])

    def test_several_issues_one_closed(self) -> None:
        self.assert_reports("def x : Nat := sorry -- TODO(#1, #3)\n", [1])

    def test_todo_on_last_line_of_comment_above(self) -> None:
        self.assert_reports("theorem t : True := by\n  -- This needs a lemma.\n  -- TODO(#1): prove it\n  sorry\n", [])

    def test_todo_on_earlier_line_of_comment_above_does_not_count(self) -> None:
        self.assert_reports("theorem t : True := by\n  -- TODO(#1): prove it;\n  -- this needs a lemma.\n  sorry\n", [4])

    def test_todo_on_first_line_of_block_comment_above_does_not_count(self) -> None:
        self.assert_reports("theorem t : True := by\n  /- TODO(#1): prove it;\n     this needs a lemma. -/\n  sorry\n", [4])

    def test_comment_two_lines_above_does_not_count(self) -> None:
        self.assert_reports("-- TODO(#1)\n\ndef x : Nat := sorry\n", [3])

    def test_code_line_above_does_not_count(self) -> None:
        self.assert_reports("def y : Nat := 0 -- TODO(#1)\ndef x : Nat := sorry\n", [2])

    def test_reference_without_todo_does_not_count(self) -> None:
        self.assert_reports("def x : Nat := sorry -- see #1\n", [1])

    def test_closed_issue(self) -> None:
        self.assert_reports("def x : Nat := sorry -- TODO(#3)\n", [1])

    def test_pull_request(self) -> None:
        self.assert_reports("def x : Nat := sorry -- TODO(#4)\n", [1])

    def test_missing_issue(self) -> None:
        self.assert_reports("def x : Nat := sorry -- TODO(#5)\n", [1])

    def test_untracked_sorry_ax(self) -> None:
        self.assert_reports("def x : Nat := sorryAx Nat false\n", [1])

    def test_tracked_sorry_ax(self) -> None:
        self.assert_reports("def x : Nat := sorryAx Nat false -- TODO(#1)\n", [])

    def test_axiom(self) -> None:
        self.assert_reports("axiom a : False\n", [1])

    def test_axiom_with_modifiers(self) -> None:
        self.assert_reports("/-- An assumption. -/\nprivate axiom a : False -- TODO(#1)\n", [2])

    def test_keywords_in_comments(self) -> None:
        source = (
            "/-! No axiom here, and no sorry. -/\n"
            "/-- Uses neither `sorry` nor `admit`.\n"
            "  /- nested -/ still a comment: axiom -/\n"
            "def x : Nat := 0 -- sorry admit axiom\n"
        )
        self.assert_reports(source, [])

    def test_keywords_in_strings(self) -> None:
        source = (
            'def s : String := "sorry \\" admit"\n'
            'def r : String := r#"axiom "sorry""#\n'
            "def c : Char := '\"'\n"
            'def t : String := "axiom"\n'
        )
        self.assert_reports(source, [])

    def test_code_in_interpolated_string(self) -> None:
        self.assert_reports('def s : String := s!"{(sorry : Nat)} sorry"\n', [1])

    def test_code_in_interpolated_string_with_space(self) -> None:
        self.assert_reports('def s : String := s! "{(sorry : Nat)}"\n', [1])

    def test_code_in_string_interpolated_by_a_macro(self) -> None:
        self.assert_reports('def f : MetaM Unit := throwError "a {(sorry : Nat)} b"\n', [1])

    def test_nested_string_in_macro_interpolation(self) -> None:
        self.assert_reports('def f : MetaM Unit := throwError "a {g "x" (sorry : Nat)} b"\n', [1])

    def test_nested_string_in_trace_interpolation(self) -> None:
        self.assert_reports('def f : CoreM Unit := do\n  trace[Meta.debug] "a {g "x" (sorry : Nat)} b"\n', [2])

    def test_string_first_in_interpolation_is_not_interpolated(self) -> None:
        self.assert_reports('def s : String := s!"{"{" ++ toString (sorry : Nat)}"\n', [1])

    def test_string_first_in_later_interpolation_is_not_interpolated(self) -> None:
        self.assert_reports('def s : String := s!"{x} {"{" ++ toString (sorry : Nat)}"\n', [1])

    def test_comment_ending_in_prefix_does_not_interpolate(self) -> None:
        self.assert_reports('def u : String := id -- like s!\n  "{"\ndef x : Nat := sorry\n', [3])

    def test_keywords_in_string_outside_braces(self) -> None:
        self.assert_reports('def s : String := "sorry {x} admit {y.sorry} axiom"\n', [])

    def test_brace_in_plain_string_does_not_hide_code(self) -> None:
        self.assert_reports('def s : String := "use { here"\ndef x : Nat := sorry\n', [2])

    def test_similar_identifiers(self) -> None:
        source = "#print axioms foo\ndef sorry' := 0\ndef x := Foo.sorry\ndef n := `sorry\ndef m := «sorry»\n"
        self.assert_reports(source, [])

    def test_identifier_with_prime_before_char(self) -> None:
        self.assert_reports("def f' := 0\ntheorem t : True := by\n  sorry\n", [3])


if __name__ == "__main__":
    unittest.main()
