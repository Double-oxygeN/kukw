#!/usr/bin/env python3
"""Tests of the command `kukw check-links`, run as a user runs it.

Each case writes a fictional project to a temporary directory, with a formal
base in `formal/` that has requirements and specs of its own, and runs the
built `kukw check-links` at the root of the project, as `scripts/test-next-id.py`
does for `kukw next-id`. Nothing is written into the repository.

The fixture package requires Kukw by its path and shares the Lake packages of
the repository (`.lake/packages`), as `formal/` does. The tests build the
command `.lake/build/bin/kukw` before the cases, so that they test the current
sources.

The fixture declares `FIX_001`, with the criteria `first` and `third` at
`proved` and `second` at `tested`, and a spec that links a theorem to `first`
only. The project has a test that links to `second`, which
`kukw.config.toml` names, so that the check of the trace link comments, which
`scripts/test-trace-comments.py` tests, reports nothing unless a case removes it.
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

"""

SPECS_LIB = """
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
    "Requirements/Fix.lean": """\
module

public import Kukw.Requirement

/-- A fictional area. -/
requirement_area FIX

/-- The system shall do three things. -/
requirement FIX_001 where
  title := "Three things"
  acceptance
    /-- The first thing holds. -/
    criterion first proved
      shall "do what it states"
    /-- The second thing is done. -/
    criterion second tested
      shall "do what it states"
    /-- The third thing holds. -/
    criterion third proved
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

public def firstThing : Nat := 1

public theorem first_holds : firstThing = 1 := by rfl
formalizes FIX_001.first as firstThing = 1 with first_holds
""",
}

LINK_THIRD = "\npublic theorem third_holds : firstThing = 1 := first_holds\nformalizes FIX_001.third as firstThing = 1 with third_holds\n"

# A requirement with a criterion at `modelChecked`, a criterion at `proved` and
# one at `untested`, which a case adds to the module of the requirements.
LEVELS = """
/-- The system shall do things at other levels. -/
requirement FIX_002 where
  title := "Other levels"
  acceptance
    /-- A model checks it. -/
    criterion checked modelChecked
      shall "do what it states"
    /-- It is proved. -/
    criterion proved_too proved
      shall "do what it states"
    /-- It is not tested. -/
    criterion untested_one untested
      shall "do what it states"
"""

# Links that the levels of their criteria do not allow: a theorem to a
# criterion at `modelChecked`, and an action of a Veil model to one at `proved`.
# An action may be linked to a criterion at `untested`.
LEVEL_LINKS = """
formalizes FIX_002.checked as firstThing = 1 with first_holds

veil module Fix

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true
}

safety [flag_bool] flag = true ∨ flag = false

#gen_spec

formalizes FIX_002.proved_too with set_flag
formalizes FIX_002.untested_one with set_flag

end Fix
"""

# A model whose invariant nothing proves, and a theorem about its runs that rests
# on it. The statement of the theorem is a definition whose value the module does
# not export, so that a module that links the theorem does not see what it is about.
HIDDEN = """\
module

public import Veil
public section

veil module Wrong

individual flag : Bool

#gen_state

after_init {
  flag := false
}

action set_flag {
  flag := true
}

invariant [wrong] flag = false
invariant [boolean] flag = true ∨ flag = false

#gen_spec

temporal (only := verify) [never_set] □ ⌜ flag = false ⌝
prove_temporal_by [never_set]
  tclear hInit hNext
  tmonotone
  unveil_temporal
  grind

def Hidden : Prop := temporal_theorem_body_of% never_set
theorem hidden : Hidden := never_set._proof

end Wrong
"""

# A definition, which a case links to a criterion, which does not build.
DEFINITION = "\npublic def fixDefinition : Nat := 0\n"

# A type, and its link to the term `thing`, which `kukw check-links` reports until
# an implementation follows it.
TYPE = "\npublic abbrev FixThing := { n : Nat // n = 1 }\n"
LINK_THING = "formalizes thing with FixThing\n"

# A proposition of `FIX_001.first` that uses the type of `thing`.
USE_THING = "public theorem thing_is_one (t : FixThing) : t.1 = 1 := t.2\nformalizes FIX_001.first as ∀ t : FixThing, t.1 = 1 with thing_is_one\n"
GLOSSARY = 'module\n\npublic import Kukw.Requirement\n\nglossary_term thing where\n  definition := "what is done"\n'
CONFIG = '[[code]]\nfiles = ["src/*.py", "tests/*.py"]\nlineComment = "#"\n'

# The implementation of the project, which links to every criterion of `FIX_001`,
# and what a case adds to it for the criteria of `FIX_002`.
IMPLEMENTATION = "# kukw: implements FIX_001.first, FIX_001.second, FIX_001.third; follows firstThing\ndef things(): pass\n"
IMPLEMENTATION_LEVELS = "# kukw: implements FIX_002.checked, FIX_002.proved_too, FIX_002.untested_one\ndef levels(): pass\n"

# The test of the project, which links to the criterion at `tested`.
TEST = "# kukw: tests FIX_001.second\ndef test_second(): pass\n"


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


NOT_BUILT = "kukw check-links: the formal base in formal/ is not built\nRun `lake build` in formal/ first.\n"


class CheckLinksTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.package = self.project / "formal"
        self.package.mkdir()
        (self.package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT) + SPECS_LIB, encoding="utf-8"
        )
        (self.package / "lean-toolchain").write_text(
            (ROOT / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8"
        )
        for path, source in MODULES.items():
            file = self.package / path
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_text(source, encoding="utf-8")
        (self.project / "kukw.config.toml").write_text(CONFIG, encoding="utf-8")
        (self.project / "src").mkdir()
        (self.project / "src" / "impl.py").write_text(IMPLEMENTATION, encoding="utf-8")
        (self.project / "tests").mkdir()
        (self.project / "tests" / "test_fix.py").write_text(TEST, encoding="utf-8")
        # Resolve the dependencies, so that the cases do not depend on whether
        # they are resolved. This builds no module of the fixture.
        self.lake("env", "true")

    def lake(self, *args: str) -> subprocess.CompletedProcess[str]:
        """Run Lake in the fixture package and fail the case if it fails."""
        result = subprocess.run(["lake", *args], cwd=self.package, capture_output=True, text=True, env=clean_env())
        self.assertEqual(result.returncode, 0, f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")
        return result

    def check_links(self, *args: str, cwd: Path | None = None) -> subprocess.CompletedProcess[str]:
        """Run `kukw check-links args` in `cwd`, by default at the root of the project."""
        return subprocess.run(
            [str(KUKW), "check-links", *args], cwd=cwd or self.project, capture_output=True, text=True, env=clean_env()
        )

    @property
    def lib(self) -> Path:
        """The directory where the build of the fixture package writes its `.olean` files."""
        return self.package / ".lake" / "build" / "lib" / "lean"

    def build(self) -> None:
        self.lake("build", "Requirements", "Specs")

    def implement(self, text: str) -> None:
        """Add `text` to the implementation of the project."""
        with (self.project / "src" / "impl.py").open("a", encoding="utf-8") as file:
            file.write(text)

    def remove_specs(self) -> None:
        """Make the fixture a formal base with requirements and no specs yet: no library `Specs` and no files of it."""
        (self.package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8"
        )
        (self.package / "Specs.lean").unlink()
        shutil.rmtree(self.package / "Specs")

    def assert_fails_with(self, stderr: str) -> None:
        """`kukw check-links` exits with status 1, prints nothing on standard output, and `stderr` alone on standard error."""
        result = self.check_links()
        self.assertEqual((result.returncode, result.stdout, result.stderr), (1, "", stderr))

    # kukw: tests TRACE_003.reported, TRACE_003.exit_status; checks CriterionLinks.mem_unlinked, CriterionLinks.not_mem_unlinked_of_ne_proved
    def test_reports_a_criterion_to_be_formalized_that_no_spec_links_to(self) -> None:
        self.build()
        result = self.check_links()
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn("error: FIX_001.third is at proved, but no spec links to it", result.stdout)
        self.assertNotIn("FIX_001.first", result.stdout)
        self.assertNotIn("FIX_001.second", result.stdout)

    # The formal base is in `formal/`, and `kukw.config.toml` does not set `formalDir`.
    # kukw: tests PROJ_001.default_dir, PROJ_003.reads_last_build, TRACE_003.run_at_root, TRACE_003.exit_status; checks FormalBaseDir.readBase_of_lookup_none, CriterionLinks.unlinked_eq_nil
    def test_reads_the_last_build(self) -> None:
        self.build()
        with (self.package / "Specs" / "Fix.lean").open("a", encoding="utf-8") as file:
            file.write(LINK_THIRD)
        self.assertEqual(self.check_links().returncode, 1)
        self.build()
        result = self.check_links()
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertIn("No problems found.", result.stdout)

    # A criterion at `tested` that no test links to is reported by the check of
    # the comments, not as linked by no spec, and fails the check.
    # kukw: tests TRACE_003.reported, TRACE_003.exit_status; checks CriterionLinks.not_mem_unlinked_of_ne_proved
    def test_a_criterion_at_tested_without_a_test(self) -> None:
        with (self.package / "Specs" / "Fix.lean").open("a", encoding="utf-8") as file:
            file.write(LINK_THIRD)
        (self.project / "tests" / "test_fix.py").write_text("def test_second(): pass\n", encoding="utf-8")
        self.build()
        result = self.check_links()
        self.assertEqual((result.returncode, result.stderr), (1, ""), result.stdout)
        lines = result.stdout.splitlines()
        self.assertIn("error: FIX_001.second is at tested, but no test links to it with `tests`", lines)
        self.assertEqual([line for line in lines if "no spec links" in line], [])

    # A criterion at `modelChecked` to which no property of a Veil model is
    # linked is reported, and so is each link that the level of its criterion
    # does not allow, with the criterion and the declaration. They fail the
    # check. A criterion at `untested` is not reported, whatever links to it.
    # kukw: tests TRACE_003.no_property, TRACE_003.outside_model, TRACE_003.not_proof, TRACE_003.exit_status; checks CriterionLinks.mem_withoutProperty, CriterionLinks.mem_disallowed, CriterionLinks.allows_modelChecked, CriterionLinks.allows_proved
    def test_reports_links_that_the_level_does_not_allow(self) -> None:
        with (self.package / "Requirements" / "Fix.lean").open("a", encoding="utf-8") as file:
            file.write(LEVELS)
        self.implement(IMPLEMENTATION_LEVELS)
        spec = self.package / "Specs" / "Fix.lean"
        source = spec.read_text(encoding="utf-8").replace("public import Kukw", "public import Veil\npublic import Kukw")
        spec.write_text(source + LINK_THIRD + LEVEL_LINKS, encoding="utf-8")
        self.build()
        result = self.check_links()
        self.assertEqual((result.returncode, result.stderr), (1, ""), result.stdout)
        errors = [line for line in result.stdout.splitlines() if line.startswith("error: ")]
        self.assertEqual(
            errors,
            [
                "error: FIX_002.checked is at modelChecked, but no property of a Veil model is linked to it inside its model",
                "error: FIX_002.checked is at modelChecked, but it links first_holds, which is not a declaration of a Veil model linked inside that model",
                "error: FIX_002.proved_too is at proved, but it links Fix.set_flag, which is neither a theorem nor a temporal property of a Veil model linked inside its model with its formula",
            ],
        )
        self.assertIn("Checked the links to 3 criteria at proved and 1 criterion at modelChecked.", result.stdout)

    # A theorem about the runs of a Veil model is not a proof of a criterion at
    # `proved`, because nothing checks the invariants that it assumes. It is found
    # also when its module does not export what it states.
    # kukw: tests TRACE_003.model_theorem, TRACE_003.exit_status; checks CriterionLinks.mem_disallowed, CriterionLinks.not_allows_proved_modelTheorem
    def test_reports_a_theorem_about_a_model(self) -> None:
        (self.package / "Specs" / "Wrong.lean").write_text(HIDDEN, encoding="utf-8")
        spec = self.package / "Specs" / "Fix.lean"
        source = spec.read_text(encoding="utf-8").replace("public import Kukw", "public import Specs.Wrong\npublic import Kukw")
        spec.write_text(
            source + "\nformalizes FIX_001.third as Wrong.Hidden with Wrong.hidden\n", encoding="utf-8"
        )
        # The proposition of the third criterion uses only this definition.
        (self.project / "src" / "impl.py").write_text(
            IMPLEMENTATION.replace("firstThing", "firstThing, Wrong.Hidden"), encoding="utf-8"
        )
        self.build()
        result = self.check_links()
        self.assertEqual((result.returncode, result.stderr), (1, ""), result.stdout)
        errors = [line for line in result.stdout.splitlines() if line.startswith("error: ")]
        self.assertEqual(
            errors,
            [
                "error: FIX_001.third is at proved, but it links Wrong.hidden, a theorem about a Veil model, whose proof may rest on invariants that nothing proves: link a temporal property of the model with its formula, inside the model"
            ],
        )

    def write_glossary(self) -> str:
        """Add a glossary with the term `thing`, which the spec imports. Returns the source of the spec."""
        (self.package / "Requirements" / "Glossary.lean").write_text(GLOSSARY, encoding="utf-8")
        spec = self.package / "Specs" / "Fix.lean"
        source = spec.read_text(encoding="utf-8").replace(
            "public import Requirements.Fix", "public import Requirements.Fix\npublic import Requirements.Glossary"
        )
        spec.write_text(source, encoding="utf-8")
        return source

    def refer_to_thing(self) -> None:
        """Let `FIX_001.first`, which is at `proved`, refer to the term `thing`."""
        requirement = self.package / "Requirements" / "Fix.lean"
        source = requirement.read_text(encoding="utf-8")
        requirement.write_text(
            source.replace("public import Kukw.Requirement\n", "public import Kukw.Requirement\npublic import Requirements.Glossary\n").replace(
                'shall "do what it states"', 'shall "do {thing}"', 1
            ),
            encoding="utf-8",
        )

    def add_spec(self, name: str, source: str) -> None:
        """Write the module `Specs.<name>` with `source`, which the root module imports."""
        (self.package / "Specs" / f"{name}.lean").write_text(source, encoding="utf-8")
        root = self.package / "Specs.lean"
        line = f"public import Specs.{name}\n"
        if line not in root.read_text(encoding="utf-8"):
            root.write_text(root.read_text(encoding="utf-8") + line, encoding="utf-8")

    def assert_does_not_build(self, message: str) -> None:
        """The specs do not build, and `message` says why."""
        result = subprocess.run(
            ["lake", "build", "Specs"], cwd=self.package, capture_output=True, text=True, env=clean_env()
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(message, result.stdout)

    def errors(self) -> list[str]:
        """What `kukw check-links` reports."""
        return [line for line in self.check_links().stdout.splitlines() if line.startswith("error: ")]

    # A type is linked to a term of the glossary, and the link is not counted as
    # one to a criterion. A definition linked to a criterion does not build. The
    # term needs an implementation, which follows the type, and a criterion that
    # refers to it.
    # kukw: tests TRACE_001.rejects_definition, TRACE_006.accepts_link, TRACE_006.links, TRACE_003.reported, TRACE_007.unimplemented_term, TRACE_007.unfollowed_definition, TRACE_007.unreferenced_term, TRACE_007.unused_type, TRACE_007.type_use, TRACE_007.report, TRACE_003.exit_status; checks MissingLinks.mem_unusedTypes, MissingLinks.mem_unusingCriteria
    def test_a_type_is_linked_to_a_term(self) -> None:
        source = self.write_glossary()
        spec = self.package / "Specs" / "Fix.lean"
        spec.write_text(source + DEFINITION + "formalizes FIX_001.third with fixDefinition\n", encoding="utf-8")
        self.assert_does_not_build("'fixDefinition' is neither a theorem nor a declaration of the Veil model")
        spec.write_text(source + TYPE + LINK_THING, encoding="utf-8")
        self.build()
        third = "error: FIX_001.third is at proved, but no spec links to it with `formalizes`"
        unreferenced = "error: no acceptance criterion refers to the term thing"
        self.assertEqual(
            self.errors(),
            [
                third,
                "error: the term thing has no implementation: no comment names it with `implements`",
                "error: FixThing is linked to the term thing, but no implementation follows it with `follows`",
                unreferenced,
            ],
        )
        self.assertIn("Checked the implementation of 3 criteria and 1 term.", self.check_links().stdout)
        self.implement("# kukw: implements thing; follows FixThing\ndef thing(): pass\n")
        self.assertEqual(self.errors(), [third, unreferenced])
        self.refer_to_thing()
        self.build()
        # `FIX_001.first` is at `proved`, and its proposition does not use the type.
        self.assertEqual(
            self.errors(),
            [
                third,
                "error: no proposition that formalizes these criteria uses the type of the term thing, to which they refer: FIX_001.first",
            ],
        )
        self.assertEqual(self.check_links().returncode, 1)
        spec.write_text(source + TYPE + LINK_THING + USE_THING, encoding="utf-8")
        self.build()
        self.assertEqual(self.errors(), [third])

    # A type is linked in the module that declares it, and a term once: a second
    # link does not build where it sees the first, also through another module,
    # and is reported where it does not.
    # kukw: tests TRACE_006.rejects_outside, TRACE_006.rejects_second_link, TRACE_007.several_types, TRACE_007.report, TRACE_003.exit_status; checks MissingLinks.mem_severalTypes, MissingLinks.mem_linkedTypes
    def test_a_term_has_one_type(self) -> None:
        source = self.write_glossary()
        self.refer_to_thing()
        self.implement("# kukw: implements thing; follows FixThing, OtherThing\ndef thing(): pass\n")
        spec = self.package / "Specs" / "Fix.lean"
        header = "module\n\npublic import Kukw.TraceLink\npublic import Requirements.Glossary\n"
        other = "\npublic abbrev OtherThing := Nat\nformalizes thing with OtherThing\n"
        spec.write_text(source + LINK_THIRD + TYPE, encoding="utf-8")
        self.add_spec("Link", header + "public import Specs.Fix\n\n" + LINK_THING)
        self.assert_does_not_build("'FixThing' is declared in Specs.Fix: a type is linked in the module that declares it")
        spec.write_text(source + LINK_THIRD + TYPE + LINK_THING + USE_THING, encoding="utf-8")
        self.add_spec("Middle", header + "public import Specs.Fix\n")
        self.add_spec("Link", header + "public import Specs.Middle\n" + other)
        self.assert_does_not_build("the term 'thing' is already linked to 'FixThing'")
        # `Specs.Middle` keeps its import to itself, so `Specs.Link` does not see the first link.
        self.add_spec("Middle", header + "import Specs.Fix\n")
        self.build()
        self.assertEqual(
            self.errors(),
            ["error: the term thing is linked more than once, to FixThing, OtherThing: one type represents a term in all specs"],
        )
        self.assertEqual(self.check_links().returncode, 1)

    # A term that a criterion at `proved` refers to needs a type.
    # kukw: tests TRACE_007.untyped_term, TRACE_007.report, TRACE_003.exit_status; checks MissingLinks.mem_untypedTerms, MissingLinks.mem_formalCriteria
    def test_a_term_of_a_proved_criterion_without_a_type(self) -> None:
        source = self.write_glossary()
        self.refer_to_thing()
        self.implement("# kukw: implements thing\ndef thing(): pass\n")
        (self.package / "Specs" / "Fix.lean").write_text(source + LINK_THIRD, encoding="utf-8")
        self.build()
        self.assertEqual(
            self.errors(),
            [
                "error: no spec links a type to the term thing with `formalizes`, but criteria at modelChecked or proved refer to it: FIX_001.first"
            ],
        )
        self.assertEqual(self.check_links().returncode, 1)

    # kukw: tests PROJ_003.reads_last_build, PROJ_003.not_built
    def test_does_not_build(self) -> None:
        olean = self.lib / "Specs.olean"
        self.assert_fails_with(NOT_BUILT)
        self.assertFalse(olean.exists())
        # The path checked above is where the build writes the module.
        self.build()
        self.assertTrue(olean.exists())

    # A formal base that is not built is reported alone, also when a file of
    # the tests cannot be read, because the files are read after it.
    # kukw: tests PROJ_003.not_built
    def test_not_built_with_a_file_that_cannot_be_read(self) -> None:
        (self.project / "tests" / "test_fix.py").write_bytes(b"\xff\xfe\n")
        self.assert_fails_with(NOT_BUILT)

    # kukw: tests TRACE_003.run_at_root, PROJ_003.not_built
    def test_a_root_module_is_not_built(self) -> None:
        self.lake("build", "Requirements")
        self.assertFalse((self.lib / "Specs.olean").exists())
        self.assert_fails_with(NOT_BUILT)

    # kukw: tests TRACE_003.run_at_root, TRACE_003.reported, TRACE_003.no_property; checks CriterionLinks.mem_unlinked, CriterionLinks.not_mem_unlinked_of_ne_proved, CriterionLinks.mem_withoutProperty
    def test_without_specs(self) -> None:
        self.remove_specs()
        with (self.package / "Requirements" / "Fix.lean").open("a", encoding="utf-8") as file:
            file.write(LEVELS)
        self.implement(IMPLEMENTATION_LEVELS)
        self.lake("build", "Requirements")
        result = self.check_links()
        self.assertEqual((result.returncode, result.stderr), (1, ""), result.stdout)
        self.assertIn("Checked the links to 3 criteria at proved and 1 criterion at modelChecked.", result.stdout)
        self.assertIn("error: FIX_001.first is at proved, but no spec links to it", result.stdout)
        self.assertIn("error: FIX_001.third is at proved, but no spec links to it", result.stdout)
        self.assertIn("error: FIX_002.proved_too is at proved, but no spec links to it", result.stdout)
        self.assertIn(
            "error: FIX_002.checked is at modelChecked, but no property of a Veil model is linked to it inside its model",
            result.stdout,
        )
        self.assertNotIn("FIX_001.second", result.stdout)
        self.assertNotIn("FIX_002.untested_one", result.stdout)

    # The modules of the specs are built, but without `Specs.lean` they are not read.
    # kukw: tests TRACE_003.run_at_root, TRACE_003.reported
    def test_does_not_read_specs_without_the_root_module(self) -> None:
        self.build()
        self.assertNotIn("FIX_001.first", self.check_links().stdout)
        (self.package / "Specs.lean").unlink()
        self.assertTrue((self.lib / "Specs" / "Fix.olean").exists())
        self.assertIn("error: FIX_001.first is at proved, but no spec links to it", self.check_links().stdout)

    # kukw: tests TRACE_003.run_at_root, PROJ_003.not_built
    def test_without_specs_not_built(self) -> None:
        self.remove_specs()
        self.assert_fails_with(NOT_BUILT)

    # kukw: tests PROJ_003.lean_version
    def test_built_with_another_lean_version(self) -> None:
        self.build()
        write_header(self.lib / "Specs" / "Fix.olean", "4.0.0", "0" * 40)
        result = self.check_links()
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn(f"kukw was built with Lean {lean_version()}", result.stderr)
        self.assertIn("Lean 4.0.0", result.stderr)
        self.assertIn("must match", result.stderr)

    # kukw: tests PROJ_001.no_default_base
    def test_not_at_the_root_of_a_project(self) -> None:
        self.build()
        for cwd in [self.package, self.package / "Specs"]:
            with self.subTest(cwd=cwd):
                result = self.check_links(cwd=cwd)
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertIn("Run it at the root of the project.", result.stderr)

    def test_usage(self) -> None:
        result = self.check_links("FIX")
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn("usage: kukw", result.stderr)


if __name__ == "__main__":
    unittest.main()
