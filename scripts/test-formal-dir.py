#!/usr/bin/env python3
"""Tests of the directory of the formal base that `kukw.config.toml` sets, run as a user runs Kukw.

The cases write a fictional project to a temporary directory, with its formal
base in `spec/formal/` and a `kukw.config.toml` at its root, and run the built
commands that read the formal base, `kukw next-id`, `kukw check-links`,
`kukw check-axioms` and `kukw show-requirements`, at the root of the project, as `scripts/test-next-id.py`,
`scripts/test-check-links.py` and `scripts/test-check-axioms.py` do for a formal
base in `formal/`. Nothing is written into the repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does. The tests build the
command `.lake/build/bin/kukw` before the cases, so that they test the current
sources. The fixture is built once for the cases that need its build, and each
case writes its own `kukw.config.toml`.

The fixture declares the area `FIX`, with `FIX_001`, whose criterion `holds`
is at `proved` and linked from a spec with a theorem, so
`kukw next-id FIX` prints `FIX_002`, `kukw check-axioms` finds no problem, and
`kukw show-requirements FIX_001` shows `FIX_001`. The project has no `code`, so
`kukw check-links` reports only that `FIX_001.holds` has no implementation.
"""

from __future__ import annotations

import os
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

[[lean_lib]]
name = "Specs"
globs = ["Specs", "Specs.+"]
"""

# The same package as `LAKEFILE`, as far as reading its build needs it.
LEAN_LAKEFILE = """\
import Lake
open Lake DSL

package fixture where
  packagesDir := "{packages}"

require kukw from "{root}"

lean_lib Requirements
lean_lib Specs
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
    /-- It holds. -/
    criterion holds proved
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

public theorem holds : True := trivial
formalizes FIX_001.holds as True with holds
""",
}

# The directory of the formal base in the fixture, relative to its root.
FORMAL_DIR = "spec/formal"

CONFIG = f'formalDir = "{FORMAL_DIR}"\n'

COMMANDS = [["next-id", "FIX"], ["check-links"], ["check-axioms"], ["show-requirements", "FIX_001"]]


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


def write_fixture(package: Path) -> None:
    """Write the formal base of the fixture to the directory `package`, and resolve its dependencies, which builds none of its modules."""
    package.mkdir(parents=True)
    (package / "lakefile.toml").write_text(
        LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8"
    )
    (package / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8")
    for path, source in MODULES.items():
        file = package / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(source, encoding="utf-8")
    lake(package, "env", "true")


def lake(package: Path, *args: str) -> None:
    """Run Lake in `package` and raise an error if it fails."""
    result = subprocess.run(["lake", *args], cwd=package, capture_output=True, text=True, env=clean_env())
    if result.returncode != 0:
        raise RuntimeError(f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")


class FormalDirTest(unittest.TestCase):
    """Cases with the fixture built once, in `spec/formal/` of the project."""

    project: Path
    package: Path

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.project = Path(tmp.name)
        cls.package = cls.project / FORMAL_DIR
        write_fixture(cls.package)
        lake(cls.package, "build", "Requirements", "Specs")

    def setUp(self) -> None:
        self.addCleanup(self.config_file.unlink, missing_ok=True)

    @property
    def config_file(self) -> Path:
        return self.project / "kukw.config.toml"

    def write_config(self, text: str) -> None:
        self.config_file.write_text(text, encoding="utf-8")

    def kukw(self, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
        """Run `kukw args` in `cwd`, by default at the root of the project."""
        return subprocess.run(
            [str(KUKW), *args], cwd=cwd or self.project, capture_output=True, text=True, env=clean_env()
        )

    def assert_works(self, args: list[str], stderr: str = "") -> None:
        """`kukw args` reads the fixture: it prints its result, and `stderr` alone on standard error, and exits with status 0, or 1 for `kukw check-links`, which reports one problem."""
        result = self.kukw(*args)
        expected = {
            "next-id": "FIX_002\n",
            "show-requirements": "FIX_001: Hold\n",
            "check-links": "Checked the implementation of 1 criterion at modelChecked or proved and of 0 terms with a declaration.\n"
            "error: FIX_001.holds is at proved, but no implementation follows a predicate, a function or an action that its propositions write, or an action of a model whose property writes none, with `follows`\n",
        }.get(args[0], "No problems found.")
        status = 1 if args[0] == "check-links" else 0
        self.assertEqual((result.returncode, result.stderr), (status, stderr), result.stdout)
        self.assertIn(expected, result.stdout)
        self.assertEqual(result.stdout.count("error: "), status, result.stdout)

    def assert_fails(self, args: list[str], *parts: str, cwd: Path | None = None) -> str:
        """`kukw args` exits with status 1, prints nothing on standard output, and each of `parts` on standard error, which it returns."""
        result = self.kukw(*args, cwd=cwd)
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        for part in parts:
            self.assertIn(part, result.stderr)
        return result.stderr

    def lock(self, directory: Path) -> None:
        """Take every permission on `directory` away until the end of the test."""
        self.addCleanup(directory.chmod, directory.stat().st_mode & 0o777)
        directory.chmod(0)

    def make_directory(self, name: str) -> Path:
        """Make the directory `name` at the root of the project, which is removed at the end of the test."""
        directory = self.project / name
        directory.mkdir()
        self.addCleanup(shutil.rmtree, directory)
        return directory

    # The fixture is in `spec/formal/`, a nested directory below the root, and
    # nothing else in the project is a formal base.
    # kukw: tests PROJ_001.every_command, PROJ_001.reads_formal_dir, PROJ_001.inside_root; checks FormalBaseDir.formalDir_of_allowed, FormalBaseDir.readBase_of_formalDir, FormalBaseDir.inside_root
    def test_reads_the_directory_that_formal_dir_sets(self) -> None:
        self.write_config(CONFIG)
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_works(args)

    # kukw: tests PROJ_001.default_dir, PROJ_001.every_command, PROJ_001.no_default_base; checks FormalBaseDir.formalDir_nil, FormalBaseDir.formalDir_of_lookup_none
    def test_without_the_setting_reads_formal(self) -> None:
        # The fixture is not in `formal/`, so the commands say that there is
        # none there, as without the file.
        for config in [None, "# no settings\n"]:
            if config is not None:
                self.write_config(config)
            for args in COMMANDS:
                with self.subTest(config=config, args=args):
                    self.assert_fails(args, "no formal base in formal/", "Run it at the root of the project.")

    # kukw: tests PROJ_001.every_command, PROJ_001.no_default_base
    def test_reads_the_file_in_the_working_directory_only(self) -> None:
        # In `src/` under the root, the file at the root is not read, so the
        # commands look for the formal base in `src/formal/`, which does not
        # exist, and do not say that the directory that `formalDir` sets has
        # none.
        self.write_config(CONFIG)
        src = self.project / "src"
        src.mkdir(exist_ok=True)
        for args in COMMANDS:
            with self.subTest(args=args):
                stderr = self.assert_fails(args, "no formal base in formal/", "Run it at the root of the project.", cwd=src)
                self.assertNotIn("formalDir", stderr)

    # kukw: tests PROJ_001.unknown_keys_warned, PROJ_001.unknown_keys_ignored; checks FormalBaseDir.formalDir_cons
    def test_warns_about_unknown_keys(self) -> None:
        # The file ends with an integer and without a line break, as some
        # editors write it.
        self.write_config(CONFIG + "table = { key = true }\nlater = 1")
        for args in COMMANDS:
            with self.subTest(args=args):
                command = args[0]
                self.assert_works(
                    args,
                    stderr=f"kukw {command}: warning: kukw.config.toml: unknown key `table` is ignored\n"
                    f"kukw {command}: warning: kukw.config.toml: unknown key `later` is ignored\n",
                )

    # kukw: tests PROJ_001.invalid_config
    def test_invalid_toml(self) -> None:
        for text in ["formalDir = \n", 'formalDir = "a"\nformalDir = "b"\n', "[formalDir\n"]:
            self.write_config(text)
            for args in COMMANDS:
                with self.subTest(text=text, args=args):
                    self.assert_fails(args, f"kukw {args[0]}: kukw.config.toml is not valid TOML")

    # kukw: tests PROJ_001.unreadable_config
    @unittest.skipIf(os.geteuid() == 0, "root can read a file with mode 000")
    def test_unreadable_config(self) -> None:
        self.write_config(CONFIG)
        self.config_file.chmod(0)
        for args in COMMANDS:
            with self.subTest(args=args):
                stderr = self.assert_fails(args)
                self.assertEqual(stderr, f"kukw {args[0]}: cannot read kukw.config.toml: permission denied (error code: 13)\n")

    # The file exists, but Kukw has no permission to look at it.
    # kukw: tests PROJ_001.unreadable_config
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_config_that_links_into_a_directory_without_permission(self) -> None:
        locked = self.make_directory("locked")
        (locked / "config.toml").write_text(CONFIG, encoding="utf-8")
        self.config_file.symlink_to("locked/config.toml")
        self.lock(locked)
        for args in COMMANDS:
            with self.subTest(args=args):
                stderr = self.assert_fails(args)
                self.assertEqual(stderr, f"kukw {args[0]}: cannot read kukw.config.toml: permission denied (error code: 13)\n")

    # The settings that the user meant are not replaced by the defaults.
    # kukw: tests PROJ_001.unreadable_config
    def test_config_that_links_to_nothing(self) -> None:
        for target in ["nothing.toml", "spec/formal/lakefile.toml/config.toml"]:
            self.config_file.symlink_to(target)
            try:
                for args in COMMANDS:
                    with self.subTest(target=target, args=args):
                        stderr = self.assert_fails(args)
                        self.assertEqual(
                            stderr,
                            f"kukw {args[0]}: cannot read kukw.config.toml: it is a symbolic link to a file that does not exist\n",
                        )
            finally:
                self.config_file.unlink()

    # kukw: tests PROJ_001.unreadable_config
    def test_config_that_is_a_directory(self) -> None:
        self.config_file.mkdir()
        self.addCleanup(self.config_file.rmdir)
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_fails(args, f"kukw {args[0]}: cannot read kukw.config.toml: ")

    # kukw: tests PROJ_001.unreadable_config
    def test_config_that_links_to_itself(self) -> None:
        self.config_file.symlink_to("kukw.config.toml")
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_fails(args, f"kukw {args[0]}: cannot read kukw.config.toml: ", "too many symbolic links")

    # kukw: tests PROJ_001.unreadable_config
    def test_config_that_is_not_valid_utf8(self) -> None:
        self.config_file.write_bytes(CONFIG.encode() + b"# \xff\xfe\n")
        for args in COMMANDS:
            with self.subTest(args=args):
                stderr = self.assert_fails(args, f"kukw {args[0]}: cannot read kukw.config.toml: ")
                self.assertIn("UTF-8", stderr)

    # kukw: tests PROJ_001.rejects_other_path, PROJ_001.invalid_config, PROJ_001.unknown_keys_warned; checks FormalBaseDir.formalDir_of_other
    def test_formal_dir_is_not_a_string(self) -> None:
        for value in ["3", "true", '["spec", "formal"]']:
            # The file ends without a line break, as some editors write it.
            # The key that Kukw does not know is reported with the error.
            self.write_config(f"later = 1\nformalDir = {value}")
            for args in COMMANDS:
                with self.subTest(value=value, args=args):
                    self.assert_fails(
                        args,
                        f"kukw {args[0]}: warning: kukw.config.toml: unknown key `later` is ignored\n",
                        "kukw.config.toml: `formalDir` must be a string",
                    )

    # kukw: tests PROJ_001.invalid_config, PROJ_001.rejects_other_path, PROJ_001.unknown_keys_warned; checks FormalBaseDir.formalDir_of_not_allowed, FormalBaseDir.allowed_slash_append, FormalBaseDir.allowed_empty
    def test_formal_dir_is_not_allowed(self) -> None:
        # Each of these paths names the fixture, from the root or from below
        # it, but is not allowed.
        for path in [str(self.package), f"./{FORMAL_DIR}", f"spec/../{FORMAL_DIR}", f"{FORMAL_DIR}/", "spec//formal", ""]:
            self.write_config(f'formalDir = "{path}"\nlater = 1\n')
            for args in COMMANDS:
                with self.subTest(path=path, args=args):
                    self.assert_fails(
                        args,
                        f"kukw {args[0]}: warning: kukw.config.toml: unknown key `later` is ignored\n",
                        "kukw.config.toml: `formalDir` is",
                        "must be a path relative to the root",
                    )

    # kukw: tests PROJ_001.symlink_rejected, PROJ_001.no_symlink, PROJ_001.inside_root; checks FormalBaseDir.readDir_eq_some_iff, FormalBaseDir.readBase_of_isLink, FormalBaseDir.firstLink_eq_some, FormalBaseDir.inside_root
    def test_rejects_a_symbolic_link_on_the_way(self) -> None:
        # Each case is the setting, the symbolic link with its target, and the
        # directory of the formal base. A link is rejected whether its target
        # is the formal base, another directory inside the project, the root,
        # a directory outside the project or nothing.
        outside = tempfile.TemporaryDirectory()
        self.addCleanup(outside.cleanup)
        cases = [
            ('formalDir = "link"\n', "link", self.package, "link"),
            ('formalDir = "alias/formal"\n', "alias", self.project / "spec", "alias/formal"),
            ('formalDir = "spec/link"\n', "spec/link", Path("formal"), "spec/link"),
            (None, "formal", Path(FORMAL_DIR), "formal"),
            (None, "formal", Path("."), "formal"),
            ('formalDir = "ext"\n', "ext", Path(outside.name), "ext"),
            ('formalDir = "gone"\n', "gone", self.project / "gone-target", "gone"),
        ]
        for config, link, target, directory in cases:
            path = self.project / link
            path.symlink_to(target, target_is_directory=True)
            try:
                if config is not None:
                    self.write_config(config)
                for args in COMMANDS:
                    with self.subTest(config=config, link=link, target=str(target), args=args):
                        stderr = self.assert_fails(args)
                        self.assertEqual(
                            stderr,
                            f"kukw {args[0]}: {link} is a symbolic link, and kukw does not read the formal base in {directory}/ through a symbolic link\n",
                        )
            finally:
                path.unlink()
                self.config_file.unlink(missing_ok=True)

    # kukw: tests PROJ_001.no_symlink, PROJ_001.inside_root; checks FormalBaseDir.readDir_eq_some_iff, FormalBaseDir.readBase_of_formalDir, FormalBaseDir.inside_root
    def test_reads_the_directory_beside_a_symbolic_link(self) -> None:
        # Symbolic links that are not on the way to the directory, also to it
        # and inside it, do not keep Kukw from reading it.
        links = [self.project / "other", self.project / "spec" / "alias", self.package / "self"]
        for link in links:
            link.symlink_to(self.package, target_is_directory=True)
            self.addCleanup(link.unlink)
        self.write_config(CONFIG)
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_works(args)

    # kukw: tests PROJ_001.no_formal_base
    def test_the_directory_has_no_formal_base(self) -> None:
        for path in ["nope", "spec"]:
            self.write_config(f'formalDir = "{path}"\n')
            for args in COMMANDS:
                with self.subTest(path=path, args=args):
                    stderr = self.assert_fails(
                        args, f"kukw {args[0]}: the directory {path}/ that `formalDir` in kukw.config.toml sets has no formal base"
                    )
                    self.assertNotIn("Run it at the root", stderr)

    # kukw: tests PROJ_001.symlink_rejected, PROJ_001.no_formal_base, PROJ_002.invalid_code
    def test_an_error_of_code_comes_before_those_of_the_directory(self) -> None:
        link = self.project / "link"
        link.symlink_to(self.package, target_is_directory=True)
        self.addCleanup(link.unlink)
        for path in ["link", "nope"]:
            self.write_config(f'formalDir = "{path}"\ncode = 1\n')
            for args in COMMANDS:
                with self.subTest(path=path, args=args):
                    stderr = self.assert_fails(args, f"kukw {args[0]}: kukw.config.toml: `code` must be an array of tables")
                    self.assertNotIn("symbolic link", stderr)
                    self.assertNotIn("no formal base", stderr)

    # kukw: tests PROJ_003.other_reason, PROJ_001.every_command
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_the_directory_cannot_be_searched(self) -> None:
        # The directory that `formalDir` sets, a directory above it, and the
        # default directory.
        formal = self.make_directory("formal")
        for config, locked, directory in [
            (CONFIG, self.package, FORMAL_DIR),
            (CONFIG, self.project / "spec", FORMAL_DIR),
            (None, formal, "formal"),
        ]:
            self.config_file.unlink(missing_ok=True)
            if config is not None:
                self.write_config(config)
            mode = locked.stat().st_mode & 0o777
            locked.chmod(0)
            try:
                for args in COMMANDS:
                    with self.subTest(locked=locked.name, config=config, args=args):
                        stderr = self.assert_fails(args)
                        self.assertEqual(
                            stderr,
                            f"kukw {args[0]}: cannot read the formal base in {directory}/: permission denied (error code: 13)\n",
                        )
            finally:
                locked.chmod(mode)

    # Lake uses `lakefile.lean` when both exist, and `lakefile.toml` when it
    # cannot look at the other, so Kukw could read another build than the one
    # of the project.
    # kukw: tests PROJ_003.other_reason
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_a_lean_lakefile_without_permission_beside_a_toml_one(self) -> None:
        self.write_config(CONFIG)
        locked = self.make_directory("locked")
        (locked / "lakefile.lean").write_text("", encoding="utf-8")
        lakefile = self.package / "lakefile.lean"
        lakefile.symlink_to(locked / "lakefile.lean")
        self.addCleanup(lakefile.unlink)
        self.lock(locked)
        for args in COMMANDS:
            with self.subTest(args=args):
                stderr = self.assert_fails(args)
                self.assertEqual(
                    stderr, f"kukw {args[0]}: cannot read the formal base in {FORMAL_DIR}/: permission denied (error code: 13)\n"
                )

    # Lake does not use the `lakefile.toml`, so it does not matter.
    # kukw: tests PROJ_001.reads_formal_dir
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_a_toml_lakefile_without_permission_beside_a_lean_one(self) -> None:
        self.write_config(CONFIG)
        locked = self.make_directory("locked")
        toml = self.package / "lakefile.toml"
        text = toml.read_text(encoding="utf-8")
        (locked / "lakefile.toml").write_text(text, encoding="utf-8")
        toml.unlink()
        self.addCleanup(toml.write_text, text, encoding="utf-8")
        self.addCleanup(toml.unlink)
        toml.symlink_to(locked / "lakefile.toml")
        lakefile = self.package / "lakefile.lean"
        lakefile.write_text(LEAN_LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8")
        self.addCleanup(lakefile.unlink)
        self.lock(locked)
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_works(args)

    # A path below a file does not exist, so it is no error of its own.
    # kukw: tests PROJ_001.no_formal_base
    def test_the_directory_is_below_a_file(self) -> None:
        self.write_config('formalDir = "kukw.config.toml/formal"\n')
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_fails(args, "the directory kukw.config.toml/formal/ that `formalDir` in kukw.config.toml sets has no formal base")

    # The specs are not taken as missing: without them, `kukw check-axioms`
    # would find no problem.
    # kukw: tests PROJ_003.other_reason
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_specs_that_link_into_a_directory_without_permission(self) -> None:
        self.write_config(CONFIG)
        locked = self.make_directory("locked")
        specs = self.package / "Specs.lean"
        text = specs.read_text(encoding="utf-8")
        (locked / "Specs.lean").write_text(text, encoding="utf-8")
        specs.unlink()
        self.addCleanup(specs.write_text, text, encoding="utf-8")
        self.addCleanup(specs.unlink)
        specs.symlink_to(locked / "Specs.lean")
        self.lock(locked)
        for args in COMMANDS:
            with self.subTest(args=args):
                if args[0] == "next-id":  # It does not read the specs.
                    self.assert_works(args)
                else:
                    stderr = self.assert_fails(args)
                    self.assertEqual(
                        stderr, f"kukw {args[0]}: cannot read {FORMAL_DIR}/Specs.lean: permission denied (error code: 13)\n"
                    )

    # kukw: tests PROJ_003.other_reason
    def test_specs_that_link_to_nothing(self) -> None:
        self.write_config(CONFIG)
        specs = self.package / "Specs.lean"
        text = specs.read_text(encoding="utf-8")
        specs.unlink()
        self.addCleanup(specs.write_text, text, encoding="utf-8")
        self.addCleanup(specs.unlink)
        specs.symlink_to("Nothing.lean")
        for args in COMMANDS:
            with self.subTest(args=args):
                if args[0] == "next-id":  # It does not read the specs.
                    self.assert_works(args)
                else:
                    stderr = self.assert_fails(args)
                    self.assertEqual(
                        stderr,
                        f"kukw {args[0]}: cannot read {FORMAL_DIR}/Specs.lean: it is a symbolic link to a file that does not exist\n",
                    )

    # The build exists, but Kukw has no permission to look at it, so the
    # commands do not say that the formal base is not built.
    # kukw: tests PROJ_003.other_reason
    @unittest.skipIf(os.geteuid() == 0, "root can search a directory with mode 000")
    def test_the_build_cannot_be_searched(self) -> None:
        self.write_config(CONFIG)
        library = self.package / ".lake" / "build" / "lib" / "lean"
        for locked, module in [
            (self.package / ".lake" / "build", "Requirements"),
            (library, "Requirements"),
            (library / "Requirements", "Requirements.Fix"),
            (library / "Specs", "Specs.Fix"),
        ]:
            mode = locked.stat().st_mode & 0o777
            locked.chmod(0)
            try:
                for args in COMMANDS:
                    with self.subTest(locked=locked.name, args=args):
                        if args[0] == "next-id" and module == "Specs.Fix":  # It does not read the specs.
                            self.assert_works(args)
                            continue
                        stderr = self.assert_fails(
                            args, f"kukw {args[0]}: cannot read the module {module} of the formal base in {FORMAL_DIR}/: permission denied"
                        )
                        self.assertNotIn("not built", stderr)
                        self.assertNotIn("lake build", stderr)
            finally:
                locked.chmod(mode)

    # The byte after the marker `olean` is the format of the header.
    # kukw: tests PROJ_003.lean_version
    def test_built_with_a_lean_version_that_cannot_be_read(self) -> None:
        olean = self.package / ".lake" / "build" / "lib" / "lean" / "Requirements" / "Fix.olean"
        data = olean.read_bytes()
        self.assertEqual(data[:5], b"olean")
        self.addCleanup(olean.write_bytes, data)
        olean.unlink()
        olean.write_bytes(data[:5] + b"\xff" + data[6:])
        self.write_config(CONFIG)
        for args in COMMANDS:
            with self.subTest(args=args):
                self.assert_fails(
                    args,
                    f"kukw {args[0]}: kukw was built with Lean ",
                    "was built with another Lean version, which kukw cannot read from the build\n",
                    "must match",
                )


class FormalDirNotBuiltTest(unittest.TestCase):
    """Cases with the fixture in `spec/formal/` of the project, not built."""

    # kukw: tests PROJ_001.every_command, PROJ_003.not_built, PROJ_003.reads_last_build
    def test_names_the_directory_when_not_built(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        project = Path(tmp.name)
        write_fixture(project / FORMAL_DIR)
        (project / "kukw.config.toml").write_text(CONFIG, encoding="utf-8")
        for args in COMMANDS:
            with self.subTest(args=args):
                result = subprocess.run([str(KUKW), *args], cwd=project, capture_output=True, text=True, env=clean_env())
                self.assertEqual(
                    (result.returncode, result.stdout, result.stderr),
                    (1, "", f"kukw {args[0]}: the formal base in {FORMAL_DIR}/ is not built\nRun `lake build` in {FORMAL_DIR}/ first.\n"),
                )
        self.assertFalse((project / FORMAL_DIR / ".lake" / "build").exists())

    # A key that Kukw does not know is still warned about, before the error.
    # kukw: tests PROJ_003.not_built, PROJ_001.unknown_keys_warned
    def test_warns_before_it_says_that_it_is_not_built(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        project = Path(tmp.name)
        write_fixture(project / FORMAL_DIR)
        (project / "kukw.config.toml").write_text(CONFIG + "later = 1\n", encoding="utf-8")
        for args in COMMANDS:
            with self.subTest(args=args):
                result = subprocess.run([str(KUKW), *args], cwd=project, capture_output=True, text=True, env=clean_env())
                self.assertEqual(
                    (result.returncode, result.stdout, result.stderr),
                    (
                        1,
                        "",
                        f"kukw {args[0]}: warning: kukw.config.toml: unknown key `later` is ignored\n"
                        f"kukw {args[0]}: the formal base in {FORMAL_DIR}/ is not built\nRun `lake build` in {FORMAL_DIR}/ first.\n",
                    ),
                )

    # kukw: tests PROJ_003.other_reason
    def test_says_why_lake_cannot_read_the_package(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        project = Path(tmp.name)
        package = project / FORMAL_DIR
        package.mkdir(parents=True)
        (package / "lakefile.toml").write_text("broken = [\n", encoding="utf-8")
        (package / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8")
        (project / "kukw.config.toml").write_text(CONFIG, encoding="utf-8")
        for args in COMMANDS:
            with self.subTest(args=args):
                result = subprocess.run([str(KUKW), *args], cwd=project, capture_output=True, text=True, env=clean_env())
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertTrue(result.stderr.startswith(f"kukw {args[0]}: `lake env` failed in {FORMAL_DIR}:\n"), result.stderr)
                self.assertIn("lakefile.toml", result.stderr)


if __name__ == "__main__":
    unittest.main()
