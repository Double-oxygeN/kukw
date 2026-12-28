#!/usr/bin/env python3
"""Tests of the check of the trace link comments of the implementation and the tests, run as a user runs `kukw check-links`.

The cases write a fictional project to a temporary directory, with its formal
base in `formal/`, files of its implementation and tests around it, and a
`kukw.config.toml` at its root that names them, and run the built command
`kukw check-links` at the root of the project. Nothing is written into the
repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does. The tests build the
command `.lake/build/bin/kukw` before the cases, so that they test the current
sources. The formal base is built once, and each case writes its own files and
`kukw.config.toml`.

The formal base declares `FIX_001`, with the criterion `holds` at `proved`,
which a spec links to, `shown` and `printed` at `tested`, and `noted` at
`untested`, and the withdrawn `FIX_002`. Its glossary declares the term `thing`,
to which `noted` refers. Its spec declares the theorem `Fix.holds_thm`, the
type `Fix.Thing`, which it links to `thing`, and `Fix.helper`, which it
links to nothing.

The texts of the files of the project are written as lists of lines, so that
no line of this file that is not a trace link of its own starts with `#` and
`kukw:`.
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

[[lean_lib]]
name = "Specs"
globs = ["Specs", "Specs.+"]
"""

MODULES = {
    "Requirements.lean": """\
module

public import Kukw.Requirement
public import Requirements.Fix
""",
    "Requirements/Glossary.lean": """\
module

public import Kukw.Requirement

glossary_term thing where
  definition := "what is noted"
""",
    "Requirements/Fix.lean": """\
module

public import Kukw.Requirement
public import Requirements.Glossary

/-- A fictional area. -/
requirement_area FIX

/-- The system shall show and print what holds. -/
requirement FIX_001 where
  title := "Show and print"
  acceptance
    /-- It holds. -/
    criterion holds proved
      shall "do what it states"
    /-- It is shown. -/
    criterion shown tested
      shall "do what it states"
    /-- It is printed. -/
    criterion printed tested
      shall "do what it states"
    /-- It is noted. -/
    criterion noted untested
      shall "note {thing}"

/-- Replaced by FIX_001. -/
withdrawn_requirement FIX_002
""",
    "Specs.lean": """\
module

public import Specs.Fix
""",
    "Specs/Fix.lean": """\
module

public import Kukw.TraceLink
public import Requirements.Fix

namespace Fix

private def inner : Nat := 1

public def size : Nat := inner

public theorem holds_thm : size = 1 := by rfl

public abbrev Thing := { n : Nat // n = 1 }

public def helper : Nat := 1

end Fix

formalizes FIX_001.holds as Fix.size = 1 with Fix.holds_thm
formalizes thing with Fix.Thing
""",
}

CONFIG = """\
[[code]]
files = ["src/**/*.lean"]
lineComment = "--"

[[code]]
files = ["tests/*.py"]
lineComment = "#"
"""

# The files of the project, as lists of lines, whose comments resolve.
MAIN = [
    "-- kukw: implements FIX_001.holds, FIX_001.shown; follows Fix.size",
    "def main := 1",
    "-- kukw: implements FIX_001.printed, FIX_001.noted",
    "def print := 2",
    "-- kukw: implements thing; follows Fix.Thing",
    "def thing := 3",
]
TESTS = [
    "# kukw: tests FIX_001.shown; checks Fix.holds_thm",
    "def test_shown(): pass",
    "# kukw: tests FIX_001.printed",
    "def test_printed(): pass",
]

# What is reported for a link at a place, such as `src/Main.lean:3`, whose range has no code.
NO_CODE = (
    "error: {}: the link covers no code: there is none before the next `kukw:` comment with the same or a lesser"
    " indentation, or before the end of the file, so write one comment directly above each declaration or command"
)


def clean_env() -> dict[str, str]:
    """The environment without the search path and the toolchain of a Lake that runs the tests, and without GitHub's variables."""
    return {
        k: v
        for k, v in os.environ.items()
        if k not in ("LEAN_PATH", "ELAN_TOOLCHAIN") and not k.startswith("GITHUB_")
    }


def setUpModule() -> None:
    result = subprocess.run(["lake", "build", "kukw"], cwd=ROOT, env=clean_env(), capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"lake build kukw failed:\n{result.stdout}{result.stderr}")


def lake(package: Path, *args: str) -> None:
    """Run Lake in `package` and raise an error if it fails."""
    result = subprocess.run(["lake", *args], cwd=package, capture_output=True, text=True, env=clean_env())
    if result.returncode != 0:
        raise RuntimeError(f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")


class TraceCommentsTest(unittest.TestCase):
    """Cases with the formal base built once, in `formal/` of the project."""

    project: Path

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.project = Path(tmp.name)
        package = cls.project / "formal"
        package.mkdir()
        (package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8"
        )
        (package / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8")
        for path, source in MODULES.items():
            file = package / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(source, encoding="utf-8")
        lake(package, "build", "Requirements", "Specs")

    def setUp(self) -> None:
        self.written: list[Path] = []
        self.addCleanup(self.remove_written)
        self.write("kukw.config.toml", CONFIG.splitlines())
        self.write("src/Main.lean", MAIN)
        self.write("tests/test_main.py", TESTS)

    def remove_written(self) -> None:
        for file in self.written:
            if file.exists():
                file.chmod(0o644)
                file.unlink()

    def write(self, path: str, lines: list[str]) -> Path:
        """Write the lines `lines` to the file `path` of the project, which the case removes when it ends."""
        file = self.project / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text("\n".join(lines) + "\n", encoding="utf-8")
        self.written.append(file)
        return file

    def check_links(self) -> subprocess.CompletedProcess[str]:
        """Run `kukw check-links` at the root of the project."""
        return subprocess.run(
            [str(KUKW), "check-links"], cwd=self.project, capture_output=True, text=True, env=clean_env()
        )

    def assert_reports(self, lines: list[str]) -> None:
        """`kukw check-links` exits with status 1, prints nothing on standard error, and prints `lines` on standard output, without what lacks an implementation."""
        self.assert_reports_all(lines, [])

    def assert_reports_all(self, lines: list[str], missing: list[str]) -> None:
        """`kukw check-links` exits with status 1, prints nothing on standard error, and prints on standard output `lines` and then `missing`, what lacks an implementation."""
        result = self.check_links()
        lines = [*lines, "Checked the implementation of 4 criteria and 1 term.", *missing]
        self.assertEqual((result.returncode, result.stderr, result.stdout), (1, "", "\n".join(lines) + "\n"))

    # kukw: tests TRACE_005.malformed, TRACE_005.term_resolved, TRACE_005.criterion_resolved; checks TraceComments.malformed_mem_problems, TraceComments.undeclaredTerm_mem_problems, TraceComments.undeclaredCriterion_mem_problems, TraceComments.withdrawnCriterion_mem_problems
    def test_reports_comments_that_name_no_declared_criterion_or_term(self) -> None:
        self.write(
            "src/Main.lean",
            MAIN
            + [
                "-- kukw: implement FIX_001.holds",
                "def a := 0",
                "-- kukw: implements FIX_009.holds, FIX_002.shown",
                "def b := 0",
                "-- kukw: implements FIX_001",
                "def c := 0",
                "-- kukw: implements FIX_001.holds, thing",
                "def d := 0",
                "-- kukw: implements gone; follows Fix.Thing",
                "def e := 0",
            ],
        )
        self.write("tests/test_main.py", TESTS + ["# kukw: tests FIX_001.gone, FIX_002.shown", "def test_gone(): pass"])
        self.assert_reports(
            [
                "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                "Checked 11 trace link comments in 2 files, and the tests of 2 criteria at tested.",
                "error: src/Main.lean:7: malformed trace link comment: unknown kind `implement`: expected `implements`, `tests` or `end`",
                "error: src/Main.lean:9: `implements` names FIX_009.holds, which is not an acceptance criterion of a declared requirement",
                "error: src/Main.lean:9: `implements` names FIX_002.shown, whose requirement FIX_002 is withdrawn",
                "error: src/Main.lean:11: malformed trace link comment: `FIX_001` is a requirement: `implements` names its acceptance criteria, such as `FIX_001.name`, or terms of the glossary",
                "error: src/Main.lean:13: malformed trace link comment: `FIX_001.holds` is an acceptance criterion and `thing` is a term: a comment names criteria or terms, not both",
                "error: src/Main.lean:15: `implements` names gone, which is not a term of the glossary",
                "error: tests/test_main.py:5: `tests` names FIX_001.gone, which is not an acceptance criterion of a declared requirement",
                "error: tests/test_main.py:5: `tests` names FIX_002.shown, whose requirement FIX_002 is withdrawn",
            ]
        )

    # kukw: tests TRACE_005.declaration_resolved, TRACE_005.reads_formal_base, TRACE_005.follows_linked, TRACE_005.checks_proposition, TRACE_005.missing_test, TRACE_005.nothing_else; checks TraceComments.unknownDeclaration_mem_problems, TraceComments.unlinkedDeclaration_mem_problems, TraceComments.notProposition_mem_problems, TraceComments.missingTest_mem_problems, TraceComments.missingTest_not_mem_problems
    def test_reports_unresolved_declarations_and_missing_tests(self) -> None:
        self.write(
            "src/Main.lean",
            MAIN
            + [
                "-- kukw: implements FIX_001.holds; follows Fix.gone, Kukw.traceLinks",
                "def a := 0",
                "-- kukw: implements FIX_001.shown; follows Fix.holds_thm, Fix.helper",
                "def b := 0",
            ],
        )
        self.write(
            "tests/test_main.py",
            [
                "# kukw: tests FIX_001.shown; checks Fix.holds_thm",
                "def test(): pass",
                "# kukw: tests FIX_001.shown; checks Fix.helper",
                "def test_helper(): pass",
            ],
        )
        self.assert_reports_all(
            [
                "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                "Checked 7 trace link comments in 2 files, and the tests of 2 criteria at tested.",
                "error: src/Main.lean:7: `follows` names Fix.gone, which is not a declaration of the formal base",
                "error: src/Main.lean:7: `follows` names Kukw.traceLinks, which is not a declaration of the formal base",
                "error: src/Main.lean:9: `follows` names Fix.holds_thm, which is neither a definition that a criterion that the comment names lets the code follow, nor a type linked to a term that it names",
                "error: src/Main.lean:9: `follows` names Fix.helper, which is neither a definition that a criterion that the comment names lets the code follow, nor a type linked to a term that it names",
                "error: tests/test_main.py:3: `checks` names Fix.helper, which is neither a theorem nor a property or a trusted invariant of a Veil model",
                "error: FIX_001.printed is at tested, but no test links to it with `tests`",
            ],
            ["error: src/Main.lean:7: `implements` names FIX_001.holds, which a spec formalizes, but `follows` names no definition that it lets the code follow: name the one that the code corresponds to, or a criterion at tested when the specs do not cover the code"],
        )

    # A criterion lets the code follow a definition that its proposition names, or that
    # only another definition uses, also a private one, which is named without its
    # module, but no type and no other definition. Code that
    # names the criterion and follows none of them is reported.
    # kukw: tests TRACE_005.followed_definitions, TRACE_005.not_followed, TRACE_005.reads_formal_base, TRACE_005.follows_linked, TRACE_007.missing_follows, TRACE_007.report, TRACE_003.exit_status; checks TraceComments.unlinkedDeclaration_mem_problems, MissingLinks.mem_missingFollows
    def test_reports_code_that_follows_no_definition(self) -> None:
        self.write(
            "src/Main.lean",
            MAIN
            + [
                "-- kukw: implements FIX_001.holds; follows Fix.inner",
                "def a := 0",
                "-- kukw: implements FIX_001.holds; follows Fix.Thing",
                "def b := 0",
                "-- kukw: implements FIX_001.holds, FIX_001.printed",
                "def c := 0",
            ],
        )
        self.assert_reports_all(
            [
                "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                "Checked 8 trace link comments in 2 files, and the tests of 2 criteria at tested.",
                "error: src/Main.lean:9: `follows` names Fix.Thing, which is neither a definition that a criterion that the comment names lets the code follow, nor a type linked to a term that it names",
            ],
            [
                "error: src/Main.lean:9: `implements` names FIX_001.holds, which a spec formalizes, but `follows` names no definition that it lets the code follow: name the one that the code corresponds to, or a criterion at tested when the specs do not cover the code",
                "error: src/Main.lean:11: `implements` names FIX_001.holds, which a spec formalizes, but `follows` names no definition that it lets the code follow: name the one that the code corresponds to, or a criterion at tested when the specs do not cover the code",
            ],
        )

    # Every problem of every comment is reported in one run.
    # kukw: tests TRACE_005.reads_comments, TRACE_005.report, TRACE_005.exit_status, TRACE_003.exit_status, TRACE_007.missing_implementation, TRACE_007.unimplemented_term, TRACE_007.unfollowed_definition, TRACE_007.report, TRACE_008.useless_end, TRACE_008.no_code, TRACE_008.report; checks MissingLinks.mem_missingImplementations, MissingLinks.mem_unimplementedTerms, MissingLinks.mem_unfollowedDefinitions, MissingLinks.missing_malformed, LinkRanges.uselessEnd_mem_problems, LinkRanges.noCode_mem_problems
    def test_reports_every_problem(self) -> None:
        self.write(
            "src/Main.lean",
            [
                "-- kukw: implement FIX_001.printed",
                "-- kukw: implements FIX_009.holds, gone, FIX_001.noted",
                "-- kukw: implements FIX_001.holds; follows Fix.gone, Fix.helper",
                "-- kukw: end",
                "-- kukw: end",
            ],
        )
        self.write(
            "tests/test_main.py",
            ["# kukw: tests FIX_001.shown; checks Fix.holds_thm", "# kukw: tests FIX_001.gone, FIX_002.shown; checks Fix.helper"],
        )
        self.assert_reports_all(
            [
                "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                "Checked 7 trace link comments in 2 files, and the tests of 2 criteria at tested.",
                "error: src/Main.lean:1: malformed trace link comment: unknown kind `implement`: expected `implements`, `tests` or `end`",
                "error: src/Main.lean:2: malformed trace link comment: `FIX_009.holds` is an acceptance criterion and `gone` is a term: a comment names criteria or terms, not both",
                "error: src/Main.lean:3: `follows` names Fix.gone, which is not a declaration of the formal base",
                "error: src/Main.lean:3: `follows` names Fix.helper, which is neither a definition that a criterion that the comment names lets the code follow, nor a type linked to a term that it names",
                "error: tests/test_main.py:2: `tests` names FIX_001.gone, which is not an acceptance criterion of a declared requirement",
                "error: tests/test_main.py:2: `tests` names FIX_002.shown, whose requirement FIX_002 is withdrawn",
                "error: tests/test_main.py:2: `checks` names Fix.helper, which is neither a theorem nor a property or a trusted invariant of a Veil model",
                "error: FIX_001.printed is at tested, but no test links to it with `tests`",
                NO_CODE.format("src/Main.lean:3"),
                "error: src/Main.lean:5: `kukw: end` ends no range: every link before it has a lesser indentation, or its range has already ended",
                NO_CODE.format("tests/test_main.py:1"),
                NO_CODE.format("tests/test_main.py:2"),
            ],
            [
                "error: FIX_001.shown has no implementation: no comment names it with `implements`",
                "error: FIX_001.printed has no implementation: no comment names it with `implements`",
                "error: FIX_001.noted has no implementation: no comment names it with `implements`",
                "error: the term thing has no implementation: no comment names it with `implements`",
                "error: Fix.Thing is linked to the term thing, but no implementation follows it with `follows`",
                "error: src/Main.lean:3: `implements` names FIX_001.holds, which a spec formalizes, but `follows` names no definition that it lets the code follow: name the one that the code corresponds to, or a criterion at tested when the specs do not cover the code",
            ],
        )

    # kukw: tests TRACE_005.exit_status, TRACE_005.report, TRACE_003.exit_status; checks TraceComments.commentProblems_implements_eq_nil, TraceComments.commentProblems_implementsTerms_eq_nil, TraceComments.commentProblems_tests_eq_nil
    def test_passes_when_every_link_resolves(self) -> None:
        result = self.check_links()
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertEqual(
            result.stdout,
            "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.\n"
            "Checked 5 trace link comments in 2 files, and the tests of 2 criteria at tested.\n"
            "Checked the implementation of 4 criteria and 1 term.\n"
            "No problems found.\n",
        )

    # A wrong range makes the command fail, also when nothing else is wrong.
    # kukw: tests TRACE_008.range, TRACE_008.indentation, TRACE_008.useless_end, TRACE_008.no_code, TRACE_003.exit_status, TRACE_005.exit_status; checks LinkRanges.range_spec, LinkRanges.lineOf_comment, LinkRanges.uselessEnd_mem_problems, LinkRanges.noCode_mem_problems
    def test_reports_the_range_of_a_link(self) -> None:
        self.write(
            "src/Main.lean",
            [
                *MAIN,
                "-- kukw: implements thing",
                "structure S where",
                "\t-- kukw: implements FIX_001.noted",
                "\tfield : Nat",
                "\t-- kukw: end",
                "\tother : Nat",
                "-- kukw: end",
                "\t-- kukw: end",
                "-- kukw: implements thing",
                "",
            ],
        )
        self.assert_reports(
            [
                "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                "Checked 11 trace link comments in 2 files, and the tests of 2 criteria at tested.",
                "error: src/Main.lean:14: `kukw: end` ends no range: every link before it has a lesser indentation, or its range has already ended",
                NO_CODE.format("src/Main.lean:15"),
            ]
        )

    # Only the lines of the named files whose text starts with their line
    # comment are read, also when they are in a string.
    # kukw: tests TRACE_005.reads_comments, TRACE_005.nothing_else; checks TraceComments.problems_cons_of_read_none
    def test_reads_the_comment_lines_of_the_named_files(self) -> None:
        self.write(
            "tests/test_main.py",
            TESTS
            + [
                "x = 1  # kukw: implements FIX_009.a",
                "-- kukw: implements FIX_009.a",
                "# see kukw: implements FIX_009.a",
                's = """',
                "   # kukw: implements FIX_008.a",
                '"""',
            ],
        )
        self.write("src/Notes.txt", ["-- kukw: implements FIX_009.a"])
        self.write("other/Bad.lean", ["-- kukw: implements FIX_009.a"])
        self.assert_reports(
            [
                "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                "Checked 6 trace link comments in 2 files, and the tests of 2 criteria at tested.",
                "error: tests/test_main.py:9: `implements` names FIX_008.a, which is not an acceptance criterion of a declared requirement",
            ]
        )

    # kukw: tests PROJ_002.not_set_reported, TRACE_005.missing_test, TRACE_007.missing_implementation, TRACE_007.unimplemented_term, TRACE_007.unfollowed_definition; checks TraceComments.missingTest_mem_problems
    def test_without_code(self) -> None:
        for config in [None, ['formalDir = "formal"']]:
            with self.subTest(config=config):
                (self.project / "kukw.config.toml").unlink(missing_ok=True)
                if config is not None:
                    self.write("kukw.config.toml", config)
                self.write("src/Main.lean", ["-- kukw: implements FIX_009.a"])
                self.assert_reports_all(
                    [
                        "Checked the links to 1 criterion at proved and 0 criteria at modelChecked.",
                        "Read no trace link comments, because kukw.config.toml sets no `code`.",
                        "Checked the tests of 2 criteria at tested.",
                        "error: FIX_001.shown is at tested, but no test links to it with `tests`",
                        "error: FIX_001.printed is at tested, but no test links to it with `tests`",
                    ],
                    [
                        "error: FIX_001.holds has no implementation: no comment names it with `implements`",
                        "error: FIX_001.shown has no implementation: no comment names it with `implements`",
                        "error: FIX_001.printed has no implementation: no comment names it with `implements`",
                        "error: FIX_001.noted has no implementation: no comment names it with `implements`",
                        "error: the term thing has no implementation: no comment names it with `implements`",
                        "error: Fix.Thing is linked to the term thing, but no implementation follows it with `follows`",
                    ],
                )

    # kukw: tests PROJ_002.unreadable_file
    def test_a_file_that_is_not_valid_utf8(self) -> None:
        (self.project / "src" / "Main.lean").write_bytes(b"-- kukw: implements FIX_001.holds\n\xff\xfe\n")
        result = self.check_links()
        self.assertEqual(
            (result.returncode, result.stdout, result.stderr),
            (1, "", "kukw check-links: cannot read src/Main.lean: it is not valid UTF-8\n"),
        )

    # kukw: tests PROJ_002.unreadable_file
    @unittest.skipIf(hasattr(os, "geteuid") and os.geteuid() == 0, "root reads a file without permission")
    def test_a_file_that_cannot_be_read(self) -> None:
        (self.project / "tests" / "test_main.py").chmod(0)
        result = self.check_links()
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertTrue(result.stderr.startswith("kukw check-links: cannot read tests/test_main.py: "), result.stderr)
        self.assertEqual(len(result.stderr.splitlines()), 1, result.stderr)


if __name__ == "__main__":
    unittest.main()
