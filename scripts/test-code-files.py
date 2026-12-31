#!/usr/bin/env python3
"""Tests of the files of the implementation and the tests that `code` in `kukw.config.toml` names, run as a user runs Kukw.

The cases write a fictional project to a temporary directory, with its formal
base in `formal/`, files of its implementation and tests around it, and a
`kukw.config.toml` at its root, and run the built command `kukw check-links`,
which finds these files, at the root of the project. Which files it finds is
seen in its warnings about patterns that match no file and in its error about
files that entries with different line comments select. Nothing is written
into the repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does. The tests build the
command `.lake/build/bin/kukw` before the cases, so that they test the current
sources. The fixture is built once, and each case writes its own
`kukw.config.toml`.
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
""",
    "Requirements/Fix.lean": """\
module

public import Kukw.Requirement

/-- A fictional area. -/
requirement_area FIX

/-- The system shall hold. -/
requirement FIX_001 where
  title := "Hold"
  acceptance
    /-- It is done. -/
    criterion holds untested
      shall "do it"
""",
}

# The files of the implementation and the tests of the project, relative to its root.
CODE = [
    "src/Main.lean",
    "src/Sub/Deep.lean",
    "src/vendor/Lib.lean",
    "src/.hidden/Secret.lean",
    "scripts/check.py",
    "README.md",
]

COMMANDS = [["next-id", "FIX"], ["check-links"], ["check-axioms"], ["show-requirements", "FIX_001"]]

# The commands that read the files of the implementation and the tests.
CODE_COMMANDS = [["check-links"], ["show-requirements", "FIX_001"]]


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


def entry(files: list[str], line_comment: str) -> str:
    """The TOML of an entry of `code`."""
    shown = ", ".join(f'"{f}"' for f in files)
    return f'[[code]]\nfiles = [{shown}]\nlineComment = "{line_comment}"\n'


class CodeFilesTest(unittest.TestCase):
    """Cases with the fixture built once, in `formal/` of the project."""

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
        lake(package, "build", "Requirements")
        for path in CODE:
            file = cls.project / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text("-- code\n", encoding="utf-8")

    def setUp(self) -> None:
        self.addCleanup(self.config_file.unlink, missing_ok=True)

    @property
    def config_file(self) -> Path:
        return self.project / "kukw.config.toml"

    def write_config(self, *entries: str) -> None:
        self.config_file.write_text("\n".join(entries), encoding="utf-8")

    def check_links(self) -> subprocess.CompletedProcess[str]:
        """Run `kukw check-links` at the root of the project."""
        return self.kukw("check-links")

    def kukw(self, *args: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([str(KUKW), *args], cwd=self.project, capture_output=True, text=True, env=clean_env())

    def assert_unmatched(self, *patterns: str | tuple[str, int]) -> None:
        """`kukw check-links` passes, and warns about exactly the patterns `patterns`, in that order, as not used.

        A pattern with `!` is given with the position of its entry, from 1.
        """
        result = self.check_links()
        warnings = "".join(
            f'kukw check-links: warning: kukw.config.toml: the pattern "{p[0]}" in entry {p[1]} of `code` excludes no file that the entry matches\n'
            if isinstance(p, tuple)
            else f'kukw check-links: warning: kukw.config.toml: the pattern "{p}" in `code` matches no file\n'
            for p in patterns
        )
        self.assertEqual((result.returncode, result.stderr), (0, warnings), result.stdout)
        self.assertIn("No problems found.", result.stdout)

    def assert_conflict(self, path: str, *comments: str) -> None:
        """`kukw check-links` fails, saying that entries with the line comments `comments` select the file `path`."""
        result = self.check_links()
        shown = ", ".join(f'"{c}"' for c in comments)
        self.assertEqual(
            (result.returncode, result.stdout, result.stderr),
            (
                1,
                "",
                f"kukw check-links: kukw.config.toml: the file {path} is selected by entries of `code` with different line comments: {shown}\n",
            ),
        )

    # kukw: tests PROJ_002.matched_files, PROJ_002.no_match_warned
    def test_finds_the_files_that_the_patterns_match(self) -> None:
        self.write_config(entry(["src/**/*.lean", "README.md"], "--"), entry(["scripts/*.py"], "#"))
        self.assert_unmatched()

    # kukw: tests PROJ_002.no_match_warned, PROJ_002.matching; checks CodeFiles.pathMatches_cons
    def test_warns_about_patterns_that_match_no_file(self) -> None:
        # A pattern with `!` that matches no file is reported too. A pattern
        # of a file that another pattern also matches, `src/Main.lean`, is not.
        self.write_config(
            entry(["src/*.lean", "src/*/*.py", "!src/none/**", "nope/**", "src/Main.lean"], "--"),
            entry(["scripts/*.lean", "scripts/*.py"], "#"),
        )
        self.assert_unmatched("src/*/*.py", ("!src/none/**", 1), "nope/**", "scripts/*.lean")

    # kukw: tests PROJ_002.no_match_warned, PROJ_002.selects
    def test_warns_about_exclusions_that_exclude_nothing_from_their_entry(self) -> None:
        # `!scripts/**` matches a file of the project, but none that
        # `src/**/*.lean` matches, as a mistyped exclusion would, and
        # `!src/**/*.py` matches no file. `!src/vendor/**` excludes a file and
        # is not reported.
        self.write_config(entry(["src/**/*.lean", "!scripts/**", "!src/**/*.py", "!src/vendor/**"], "--"))
        self.assert_unmatched(("!scripts/**", 1), ("!src/**/*.py", 1))
        # A copy of an exclusion is reported for the entry from which it excludes nothing.
        self.write_config(entry(["scripts/*.py", "!src/vendor/**"], "#"), entry(["src/**/*.lean", "!src/vendor/**"], "--"))
        self.assert_unmatched(("!src/vendor/**", 1))

    # kukw: tests PROJ_002.hidden, PROJ_002.no_match_warned; checks CodeFiles.pathMatches_doubleStar, CodeFiles.hidden_of_componentMatches
    def test_does_not_read_hidden_files_unless_named(self) -> None:
        self.write_config(entry(["src/*/Secret.lean", "**/Secret.lean", "src/.*/Secret.lean", "src/.hidden/*"], "--"))
        self.assert_unmatched("src/*/Secret.lean", "**/Secret.lean")

    # kukw: tests PROJ_002.matched_files, PROJ_002.no_match_warned
    def test_does_not_read_the_formal_base(self) -> None:
        self.write_config(entry(["formal/**/*.lean", "**/Fix.lean", "src/Main.lean"], "--"))
        self.assert_unmatched("formal/**/*.lean", "**/Fix.lean")

    # kukw: tests PROJ_002.no_symlinks, PROJ_002.no_match_warned
    def test_does_not_follow_symbolic_links(self) -> None:
        links = [self.project / "linked", self.project / "Linked.lean"]
        for link in links:
            self.addCleanup(link.unlink, missing_ok=True)
        links[0].symlink_to(self.project / "src", target_is_directory=True)
        links[1].symlink_to(self.project / "src" / "Main.lean")
        self.write_config(entry(["linked/*.lean", "Linked.lean", "src/Main.lean"], "--"))
        self.assert_unmatched("linked/*.lean", "Linked.lean")

    # kukw: tests PROJ_002.one_line_comment, PROJ_002.ambiguous_line_comment; checks CodeFiles.lineCommentOf_none, CodeFiles.codeFiles_eq_none
    def test_a_file_with_two_line_comments_is_an_error(self) -> None:
        self.write_config(entry(["src/**/*.lean"], "--"), entry(["src/Sub/*.lean"], "//"), entry(["src/*/Deep.lean"], "--"))
        self.assert_conflict("src/Sub/Deep.lean", "--", "//")

    # kukw: tests PROJ_002.selects, PROJ_002.one_line_comment; checks CodeFiles.selects_iff, CodeFiles.lineCommentOf_some
    def test_a_pattern_with_bang_excludes_files_from_its_entry(self) -> None:
        # Without the exclusion, both entries select `src/vendor/Lib.lean`.
        self.write_config(entry(["src/**/*.lean"], "--"), entry(["src/vendor/*.lean"], "//"))
        self.assert_conflict("src/vendor/Lib.lean", "--", "//")
        # With it, in either order, only the second does.
        for files in [["src/**/*.lean", "!src/vendor/**"], ["!src/vendor/**", "src/**/*.lean"]]:
            with self.subTest(files=files):
                self.write_config(entry(files, "--"), entry(["src/vendor/*.lean"], "//"))
                self.assert_unmatched()
        # A pattern with `!` does not exclude files from another entry: both
        # entries still select the file.
        self.write_config(
            entry(["src/**/*.lean"], "--"), entry(["src/vendor/*.lean"], "//"), entry(["scripts/*.py", "!src/vendor/**"], "#")
        )
        self.assert_conflict("src/vendor/Lib.lean", "--", "//")

    # kukw: tests PROJ_002.invalid_code, PROJ_002.rejects_other_code, PROJ_002.rejects_other_pattern
    def test_invalid_code_is_an_error_of_every_command(self) -> None:
        for text, message in [
            ('code = "src/*.lean"\n', "`code` must be an array of tables"),
            (entry(["../src/*.lean"], "--"), 'the pattern "../src/*.lean" in `code` is not allowed'),
            (entry(["!src/**"], "--"), 'an entry of `code` with the files ["!src/**"] has no pattern without `!`'),
            (entry(["src/*.lean"], "- -"), '`lineComment` in `code` is "- -"'),
        ]:
            self.config_file.write_text(text, encoding="utf-8")
            for args in COMMANDS:
                with self.subTest(text=text, args=args):
                    result = self.kukw(*args)
                    self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                    self.assertIn(f"kukw {args[0]}: kukw.config.toml: {message}", result.stderr)

    def assert_only_error(self, args: list[str], *messages: str) -> None:
        """`kukw` with the arguments `args` fails and prints the error that starts with the first of `messages` and has the others, and no warning."""
        result = self.kukw(*args)
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertTrue(result.stderr.startswith(f"kukw {args[0]}: {messages[0]}"), result.stderr)
        for message in messages[1:]:
            self.assertIn(message, result.stderr)
        self.assertNotIn("warning", result.stderr)
        self.assertEqual(result.stderr.count(f"kukw {args[0]}: "), 1, result.stderr)

    # kukw: tests PROJ_002.unsearchable_directory, PROJ_002.no_match_warned
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_a_directory_that_cannot_be_searched(self) -> None:
        directory = self.project / "src" / "vendor"
        self.addCleanup(directory.chmod, 0o755)
        directory.chmod(0)
        # A pattern with `!` does not keep Kukw from searching a directory,
        # `src/*` matches the path of the directory, and `nope/**` matches no
        # file, which is not reported.
        for files in [["src/**/*.lean"], ["src/**/*.lean", "!src/vendor/**"], ["src/*"], ["src/**/*.lean", "nope/**"]]:
            self.write_config(entry(files, "--"))
            for args in CODE_COMMANDS:
                with self.subTest(files=files, args=args):
                    self.assert_only_error(
                        args, "cannot search the files that `code` in kukw.config.toml names: permission denied", "src/vendor"
                    )
            for args in COMMANDS:
                if args not in CODE_COMMANDS:
                    with self.subTest(files=files, args=args):
                        result = self.kukw(*args)
                        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        # An error of the directory of the formal base comes first.
        self.write_config('formalDir = "nope"\n', entry(["src/**/*.lean"], "--"))
        for args in CODE_COMMANDS:
            with self.subTest(args=args):
                self.assert_only_error(args, "the directory nope/ that `formalDir` in kukw.config.toml sets has no formal base")
        # No pattern may match a file in the directory, or matches its path, so it is not searched.
        self.write_config(entry(["src/*.lean"], "--"))
        self.assert_unmatched()

    # kukw: tests PROJ_002.ambiguous_line_comment, PROJ_002.no_match_warned, PROJ_002.unreadable_file, VIEW_001.undeclared_id
    def test_one_error_when_several_apply(self) -> None:
        # `src/Bad.lean` is not valid UTF-8, `nope/**` matches no file, and
        # `NOPE_001` is not declared. `Specs.lean` has no build.
        bad = self.project / "src" / "Bad.lean"
        self.addCleanup(bad.unlink, missing_ok=True)
        bad.write_bytes(b"\xff\xfe\n")
        specs = self.project / "formal" / "Specs.lean"
        self.addCleanup(specs.unlink, missing_ok=True)
        specs.write_text("module\n", encoding="utf-8")
        commands = [*CODE_COMMANDS, ["show-requirements", "NOPE_001"]]
        conflict = [entry(["src/**/*.lean", "nope/**"], "--"), entry(["src/Main.lean"], "//")]
        for args in commands:
            with self.subTest(args=args):
                self.write_config('formalDir = "nope"\n', *conflict)
                self.assert_only_error(args, "the directory nope/ that `formalDir` in kukw.config.toml sets has no formal base")
                self.write_config(*conflict)
                self.assert_only_error(args, "kukw.config.toml: the file src/Main.lean is selected by entries")
                self.write_config(entry(["src/**/*.lean"], "--"))
                self.assert_only_error(args, "the formal base in formal/ is not built")
        # The warning comes before an error that is found after the files are.
        self.write_config(entry(["src/**/*.lean", "nope/**"], "--"))
        for args in commands:
            with self.subTest(args=args):
                result = self.kukw(*args)
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertIn('the pattern "nope/**" in `code` matches no file', result.stderr)
                self.assertIn("the formal base in formal/ is not built", result.stderr)
                self.assertNotIn("Bad.lean", result.stderr)
                self.assertNotIn("NOPE_001", result.stderr)

    # kukw: tests PROJ_002.not_set
    def test_without_code_no_file_is_searched(self) -> None:
        for text in [None, 'formalDir = "formal"\n']:
            if text is not None:
                self.config_file.write_text(text, encoding="utf-8")
            with self.subTest(text=text):
                self.assert_unmatched()


if __name__ == "__main__":
    unittest.main()
