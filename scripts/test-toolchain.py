#!/usr/bin/env python3
"""Tests that the Lean toolchain follows the pinned Veil revision, and that `formal/` has the toolchain and the git dependencies of the root package.

Three checks read the files of a project and the checkout of Veil that
`lake build` makes in its Lake packages, so they run after the build and
without the network:

1. `lean-toolchain` is identical to the `lean-toolchain` of the Veil revision
   pinned in `lake-manifest.json`. The checkout of Veil is first checked to be
   at that revision, so that its `lean-toolchain` is never one of another
   revision.
2. `formal/lean-toolchain` is identical to `lean-toolchain`.
3. The git dependencies of `formal/lake-manifest.json` and their revisions are
   the same as those of `lake-manifest.json`.

Each check is a function of the root of a project that returns its error, or
`None`. The cases of `RepositoryTest` run the checks on this repository, and
those of `CheckTest` run them on fictional projects in temporary directories,
so that each error is checked to name the file and the two values.
"""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

MANIFEST = "lake-manifest.json"
FORMAL_MANIFEST = "formal/lake-manifest.json"


def read_toolchain(path: Path) -> str:
    """The toolchain named in the file `path`, without its trailing newlines."""
    return path.read_text(encoding="utf-8").rstrip("\n")


def read_manifest(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def git_env() -> dict[str, str]:
    """The environment without git's variables, so that git finds the repository from its working directory."""
    return {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}


def veil_error(root: Path) -> str | None:
    """Check 1: the error if `lean-toolchain` is not that of the Veil revision pinned in `lake-manifest.json`, or if Veil is not checked out at that revision."""
    manifest = read_manifest(root / MANIFEST)
    veil = next((p for p in manifest["packages"] if p.get("name") == "veil"), None)
    if veil is None or not veil.get("rev"):
        return f"{MANIFEST} has no Veil package with a revision"
    rev = veil["rev"]
    checkout = root / manifest.get("packagesDir", ".lake/packages") / "veil"
    where = checkout.relative_to(root).as_posix()
    if not checkout.is_dir():
        return f"{where} does not exist; run 'lake build' at the root to check out Veil {rev}"
    # Without a ceiling, git would find the repository that contains the
    # checkout, such as the project itself, when the checkout is not one.
    head = subprocess.run(
        ["git", "rev-parse", "HEAD"],
        cwd=checkout,
        env={**git_env(), "GIT_CEILING_DIRECTORIES": str(checkout.resolve().parent)},
        capture_output=True,
        text=True,
    )
    if head.returncode != 0:
        return f"{where} is not a git checkout of Veil: {head.stderr.strip()}"
    if head.stdout.strip() != rev:
        return (
            f"{where} is at '{head.stdout.strip()}', but {MANIFEST} pins Veil '{rev}'; "
            "run 'lake build' at the root to check out the pinned revision"
        )
    expected = read_toolchain(checkout / "lean-toolchain")
    actual = read_toolchain(root / "lean-toolchain")
    if expected != actual:
        return f"lean-toolchain is '{actual}', but Veil {rev} uses '{expected}' ({where}/lean-toolchain)"
    return None


def formal_toolchain_error(root: Path) -> str | None:
    """Check 2: the error if `formal/lean-toolchain` is not identical to `lean-toolchain`."""
    formal = read_toolchain(root / "formal" / "lean-toolchain")
    actual = read_toolchain(root / "lean-toolchain")
    if formal != actual:
        return f"formal/lean-toolchain is '{formal}', but lean-toolchain is '{actual}'"
    return None


def git_revisions(path: Path) -> dict[str, str]:
    """The revision of each git dependency in the manifest `path`, by name."""
    return {p["name"]: p["rev"] for p in read_manifest(path)["packages"] if p.get("type") == "git"}


def formal_dependencies_error(root: Path) -> str | None:
    """Check 3: the error if the git dependencies of `formal/lake-manifest.json` or their revisions differ from those of `lake-manifest.json`."""
    revs = git_revisions(root / MANIFEST)
    formal_revs = git_revisions(root / FORMAL_MANIFEST)
    lines = [
        f"  {name}: '{revs.get(name, 'none')}' in {MANIFEST}, '{formal_revs.get(name, 'none')}' in {FORMAL_MANIFEST}"
        for name in sorted(revs.keys() | formal_revs.keys())
        if revs.get(name) != formal_revs.get(name)
    ]
    if lines:
        return "\n".join(
            [
                f"The git dependencies of {FORMAL_MANIFEST} or their revisions differ from {MANIFEST}; "
                "the formal base has the same git dependencies as the root package, "
                "so run 'lake update' in formal/ after changing them in the root package:",
                *lines,
            ]
        )
    return None


class RepositoryTest(unittest.TestCase):
    """The checks on this repository, after `lake build`."""

    def test_toolchain_matches_veil(self) -> None:
        error = veil_error(ROOT)
        if error is not None:
            self.fail(error)

    def test_formal_toolchain_matches_root(self) -> None:
        error = formal_toolchain_error(ROOT)
        if error is not None:
            self.fail(error)

    def test_formal_dependencies_match_root(self) -> None:
        error = formal_dependencies_error(ROOT)
        if error is not None:
            self.fail(error)


TOOLCHAIN = "leanprover/lean4:v4.35.0"
OTHER_TOOLCHAIN = "leanprover/lean4:v4.36.0"
BATTERIES_REV = "1" * 40


def git_packages(revs: dict[str, str]) -> list[dict[str, str]]:
    """The entries of a manifest for git dependencies with the revisions `revs`, by name."""
    return [{"type": "git", "name": name, "rev": rev} for name, rev in revs.items()]


def git(cwd: Path, *args: str) -> str:
    """Run git in `cwd`, as a fictional author, and return its output."""
    result = subprocess.run(
        ["git", "-c", "user.name=test", "-c", "user.email=test@example.com", "-c", "commit.gpgsign=false", *args],
        cwd=cwd,
        env=git_env(),
        capture_output=True,
        text=True,
        check=True,
    )
    return result.stdout.strip()


class CheckTest(unittest.TestCase):
    """The checks on fictional projects, each in a temporary directory of its own.

    The project of a case pins the revision of a fictional Veil that is checked
    out in `.lake/packages/veil`, and one more git dependency; `formal/`
    requires the root package by its path, as in this repository. Each case
    changes one file of the project, written by `write_project`.
    """

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        veil = self.root / ".lake" / "packages" / "veil"
        veil.mkdir(parents=True)
        git(veil, "init", "-q")
        (veil / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
        git(veil, "add", "lean-toolchain")
        git(veil, "commit", "-q", "-m", "veil")
        self.veil_rev = git(veil, "rev-parse", "HEAD")
        self.write_project()

    def write_project(
        self,
        *,
        toolchain: str = TOOLCHAIN,
        formal_toolchain: str = TOOLCHAIN,
        pinned_veil_rev: str | None = None,
        formal_revs: dict[str, str] | None = None,
    ) -> None:
        """Write the files of the project; by default, every check passes."""
        revs = {"veil": pinned_veil_rev or self.veil_rev, "batteries": BATTERIES_REV}
        if formal_revs is None:
            formal_revs = revs
        (self.root / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
        (self.root / "formal").mkdir(exist_ok=True)
        (self.root / "formal" / "lean-toolchain").write_text(formal_toolchain + "\n", encoding="utf-8")
        root_manifest = {"packagesDir": ".lake/packages", "packages": git_packages(revs)}
        formal_manifest = {
            "packagesDir": "../.lake/packages",
            "packages": [{"type": "path", "name": "kukw", "dir": ".."}, *git_packages(formal_revs)],
        }
        (self.root / MANIFEST).write_text(json.dumps(root_manifest), encoding="utf-8")
        (self.root / FORMAL_MANIFEST).write_text(json.dumps(formal_manifest), encoding="utf-8")

    def test_matching_project(self) -> None:
        self.assertIsNone(veil_error(self.root))
        self.assertIsNone(formal_toolchain_error(self.root))
        self.assertIsNone(formal_dependencies_error(self.root))

    def test_toolchain_differs_from_veil(self) -> None:
        self.write_project(toolchain=OTHER_TOOLCHAIN, formal_toolchain=OTHER_TOOLCHAIN)
        error = veil_error(self.root)
        self.assertIsNotNone(error)
        self.assertIn(f"lean-toolchain is '{OTHER_TOOLCHAIN}', but Veil {self.veil_rev} uses '{TOOLCHAIN}'", error)

    def test_veil_at_other_revision(self) -> None:
        # The toolchain also differs, but the checkout of another revision is
        # reported instead of its toolchain.
        other = "0" * 40
        self.write_project(toolchain=OTHER_TOOLCHAIN, formal_toolchain=OTHER_TOOLCHAIN, pinned_veil_rev=other)
        error = veil_error(self.root)
        self.assertEqual(
            error,
            f".lake/packages/veil is at '{self.veil_rev}', but {MANIFEST} pins Veil '{other}'; "
            "run 'lake build' at the root to check out the pinned revision",
        )

    def test_veil_not_checked_out(self) -> None:
        (self.root / ".lake" / "packages" / "veil").rename(self.root / "veil")
        error = veil_error(self.root)
        self.assertIsNotNone(error)
        self.assertIn(".lake/packages/veil does not exist", error)
        self.assertIn(self.veil_rev, error)

    def test_veil_not_a_checkout(self) -> None:
        # The project is a repository of its own, as this one is, so the
        # error does not name the revision of the project instead.
        git(self.root, "init", "-q")
        git(self.root, "commit", "-q", "--allow-empty", "-m", "project")
        veil = self.root / ".lake" / "packages" / "veil"
        (veil / ".git").rename(self.root / "veil.git")
        error = veil_error(self.root)
        self.assertIsNotNone(error)
        self.assertTrue(error.startswith(".lake/packages/veil is not a git checkout of Veil"), error)

    def test_no_veil_in_manifest(self) -> None:
        (self.root / MANIFEST).write_text(json.dumps({"packages": []}), encoding="utf-8")
        self.assertEqual(veil_error(self.root), f"{MANIFEST} has no Veil package with a revision")

    def test_formal_toolchain_differs(self) -> None:
        self.write_project(formal_toolchain=OTHER_TOOLCHAIN)
        self.assertIsNone(veil_error(self.root))
        self.assertEqual(
            formal_toolchain_error(self.root),
            f"formal/lean-toolchain is '{OTHER_TOOLCHAIN}', but lean-toolchain is '{TOOLCHAIN}'",
        )

    def test_formal_dependency_revision_differs(self) -> None:
        other = "2" * 40
        self.write_project(formal_revs={"veil": self.veil_rev, "batteries": other})
        error = formal_dependencies_error(self.root)
        self.assertIsNotNone(error)
        self.assertIn("run 'lake update' in formal/", error)
        self.assertIn(f"  batteries: '{BATTERIES_REV}' in {MANIFEST}, '{other}' in {FORMAL_MANIFEST}", error)
        self.assertNotIn("veil:", error)

    def test_formal_dependency_missing(self) -> None:
        self.write_project(formal_revs={"veil": self.veil_rev})
        error = formal_dependencies_error(self.root)
        self.assertIsNotNone(error)
        self.assertIn(f"  batteries: '{BATTERIES_REV}' in {MANIFEST}, 'none' in {FORMAL_MANIFEST}", error)

    def test_formal_dependency_extra(self) -> None:
        self.write_project(formal_revs={"veil": self.veil_rev, "batteries": BATTERIES_REV, "aesop": "3" * 40})
        error = formal_dependencies_error(self.root)
        self.assertIsNotNone(error)
        self.assertIn(f"  aesop: 'none' in {MANIFEST}, '{'3' * 40}' in {FORMAL_MANIFEST}", error)


if __name__ == "__main__":
    unittest.main()
