#!/usr/bin/env python3
"""Tests of the command `kukw show-requirements`, run as a user runs it.

Each project is a fictional one in a temporary directory, with a formal base in
`formal/` that has requirements and specs of its own, as in
`scripts/test-check-links.py`, and the built `kukw show-requirements` is run at
its root. Nothing is written into the repository.

The fixture declares the area `FIX`, with `FIX_001`, whose criterion `first`
is at `proved` and `second` at `tested`, and the withdrawn `FIX_002`, and then
the area `ALT`, with `ALT_001`, whose criterion `done` is at `untested` and
`checked` at `modelChecked`, so that the order of the IDs differs from the
order of the declarations. The glossary has five terms: `done` refers to
`other_thing`, whose definition refers to `thing`, `checked` refers to
`a_model` and `leading`, and nothing refers to `unused`. The spec with the model
links a type to `other_thing` and to `a_model`, and a component of the state to
`leading`, and no spec links a declaration to `thing`. A spec links a theorem to
`first`. The project has a test that links to `second` and an implementation that
follows its spec and the model, which `kukw.config.toml` names, and a comment of a
wrong form.

The cases that only read the project share one project, built once, whose specs
also have a Veil model with a property linked to `first`, and the property and
an action linked to `checked`. The cases that change the project each write one
of their own, without the model.
"""

from __future__ import annotations

import os
import pty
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
public import Requirements.Glossary
public import Requirements.Fix
public import Requirements.Alt
""",
    "Requirements/Glossary.lean": """\
module

public import Kukw.Requirement

glossary_term thing where
  definition := "what the system does"

glossary_term unused where
  definition := "a {thing} that no criterion refers to"

glossary_term other_thing where
  display := "something else"
  definition := "a {thing} other than the first two"

glossary_term a_model where
  display := "a model"
  definition := "what a spec states"

glossary_term leading where
  definition := "said of what is elected"
""",
    "Requirements/Fix.lean": """\
module

public import Kukw.Requirement

/-- A fictional area. -/
requirement_area FIX

/-- The system shall do two things. -/
requirement FIX_001 where
  title := "Two things"
  acceptance
    /-- The first thing holds. -/
    criterion first proved
      when "the first thing is asked for"
      shall "do the first thing"
    /-- The second thing is done. -/
    criterion second tested
      if "the second thing goes wrong"
      shall "report it"

/-- Replaced by FIX_001, which covers it. -/
withdrawn_requirement FIX_002
""",
    "Requirements/Alt.lean": """\
module

public import Kukw.Requirement
public import Requirements.Glossary

/-- Another fictional area. -/
requirement_area ALT

/-- The system shall do something else. -/
requirement ALT_001 where
  title := "Something else"
  acceptance
    /-- Something else is done. -/
    criterion done untested
      shall "do {other_thing}"
    /-- A model checks it. -/
    criterion checked modelChecked
      shall "do what {a_model} states of what is {leading}"
""",
    "Specs.lean": """\
module

public import Specs.Fix
""",
    "Specs/Fix.lean": """\
module

public import Kukw.TraceLink
public import Requirements.Fix

/-- The first thing. -/
public def firstThing (n : Nat) : Nat := n

/-- The first thing holds for every number. -/
public theorem first_holds (n : Nat) : firstThing n = n := by rfl
formalizes FIX_001.first as ∀ n : Nat, firstThing n = n with first_holds
""",
}

# A Veil model, which only the shared project has, so that the cases that
# build a project of their own do not build it.
MODEL = {
    "Specs.lean": """\
module

public import Specs.Fix
public import Specs.Leader
""",
    "Specs/Leader.lean": """\
module

public import Veil
public import Kukw.TraceLink
public import Requirements.Fix
public import Requirements.Alt

set_option veil.smt.trust false

veil module Leader

type node
relation leader : node → Bool

#gen_state

-- A leader, which is not shown with this comment.
ghost function Leaders : Type := { n : node // leader n }

after_init {
  leader N := false
}

action elect (n : node) {
  require ∀ m, ¬ leader m
  leader n := true
}

action rest {
  pure ()
}

safety [single_leader] leader N ∧ leader M → N = M -- a comment that is not shown

#gen_spec

#gen_theorems

temporal (only := verify) [elected_once] □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ leader n ⌝))
prove_temporal_by [elected_once]
  tclear hInit hNext hInv
  tmonotone
  unveil_temporal
  grind

prove_progress_by
  unfold NextStep
  rw [exists_comm]
  exact ⟨Label.rest, by simp only [NextTr, rest.ext.tr]; exact ⟨_, rfl⟩⟩

formalizes FIX_001.first as □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ leader n ⌝)) with elected_once
formalizes ALT_001.checked with single_leader, elect
formalizes a_model with Leaders
formalizes leading with leader

end Leader

/-- What is not the first two. -/
public structure Other where
  /-- Its number. -/
  number : Nat
  other : number > 2
formalizes other_thing with Other
""",
}

CONFIG = '[[code]]\nfiles = ["src/*.py", "tests/*.py"]\nlineComment = "#"\n'

# The implementation of the project. Each line is a string of its own, so that no
# line of this file that is not a trace link of its own starts with `#` and `kukw:`.
IMPLEMENTATION = "\n".join([
    "# kukw: follows firstThing",
    "def first(): pass",
    "# kukw: follows Leader.elect",
    "def something_else(): pass",
    "# kukw: follows Leader.Leaders",
    "class Model: pass",
    "# kukw: follows Leader.leader",
    "leading = {}",
]) + "\n"

# The test of the project, which links to the criterion at `tested`, and a
# comment of a wrong form, which names the other criterion.
TEST = "# kukw: tests FIX_001.second; checks first_holds\ndef test_second(): pass\n# kukw: tests FIX_001.first FIX_001.second\n"

NOT_BUILT = "kukw show-requirements: the formal base in formal/ is not built\nRun `lake build` in formal/ first.\n"


def clean_env(**extra: str) -> dict[str, str]:
    """The environment without the search path and the toolchain of a Lake that runs the tests, without GitHub's variables and `NO_COLOR`, and with `extra`."""
    env = {
        k: v
        for k, v in os.environ.items()
        if k not in ("LEAN_PATH", "ELAN_TOOLCHAIN", "NO_COLOR") and not k.startswith("GITHUB_")
    }
    env.update(extra)
    return env


def lean_version() -> str:
    """The Lean version that `kukw` is built with: that of the toolchain of the repository, such as `4.35.0` for `leanprover/lean4:v4.35.0`."""
    return (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().rsplit(":v", 1)[1]


def write_header(olean: Path, version: str, githash: str) -> None:
    """Rewrite the Lean version and the commit in the header of the `.olean` file `olean`, as if another Lean had built it, as `scripts/test-check-links.py` does."""
    data = bytearray(olean.read_bytes())
    data[7:40] = version.encode().ljust(33, b"\0")
    data[40:80] = githash.encode().ljust(40, b"\0")
    olean.unlink()
    olean.write_bytes(bytes(data))


def write_project(project: Path, model: bool) -> Path:
    """Write the fictional project to `project`, with the Veil model when `model` holds, and resolve the dependencies of its formal base without building it. Returns the directory of the formal base."""
    package = project / "formal"
    package.mkdir()
    (package / "lakefile.toml").write_text(
        LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT) + SPECS_LIB, encoding="utf-8"
    )
    (package / "lean-toolchain").write_text((ROOT / "lean-toolchain").read_text(encoding="utf-8"), encoding="utf-8")
    for path, source in (MODULES | (MODEL if model else {})).items():
        file = package / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(source, encoding="utf-8")
    (project / "kukw.config.toml").write_text(CONFIG, encoding="utf-8")
    (project / "src").mkdir()
    (project / "src" / "impl.py").write_text(IMPLEMENTATION, encoding="utf-8")
    (project / "tests").mkdir()
    (project / "tests" / "test_fix.py").write_text(TEST, encoding="utf-8")
    lake(package, "env", "true")
    return package


def lake(package: Path, *args: str) -> None:
    """Run Lake in the package `package`, and raise if it fails."""
    result = subprocess.run(["lake", *args], cwd=package, capture_output=True, text=True, env=clean_env())
    if result.returncode != 0:
        raise RuntimeError(f"lake {' '.join(args)} failed:\n{result.stdout}{result.stderr}")


def show(project: Path, *args: str, **env: str) -> subprocess.CompletedProcess[str]:
    """Run `kukw show-requirements args` at the root of `project`, with standard output a pipe, and the variables `env` added to the environment."""
    return subprocess.run(
        [str(KUKW), "show-requirements", *args], cwd=project, capture_output=True, text=True, env=clean_env(**env)
    )


def show_on_terminal(project: Path, *args: str, **env: str) -> tuple[int, str]:
    """Run `kukw show-requirements args` at the root of `project`, with standard output a terminal. Returns the exit status and the output."""
    controller, terminal = pty.openpty()
    try:
        process = subprocess.Popen(
            [str(KUKW), "show-requirements", *args],
            cwd=project,
            stdout=terminal,
            stderr=subprocess.DEVNULL,
            env=clean_env(**env),
        )
    finally:
        os.close(terminal)
    output = bytearray()
    while True:
        try:
            chunk = os.read(controller, 4096)
        except OSError:
            break
        if not chunk:
            break
        output += chunk
    os.close(controller)
    return process.wait(), output.decode()


def setUpModule() -> None:
    result = subprocess.run(["lake", "build", "kukw"], cwd=ROOT, env=clean_env(), capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"lake build kukw failed:\n{result.stdout}{result.stderr}")


class SharedProjectTest(unittest.TestCase):
    """The cases that read the shared project, which is built once."""

    project: Path

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.project = Path(tmp.name)
        package = write_project(cls.project, model=True)
        lake(package, "build", "Requirements", "Specs")

    # kukw: tests VIEW_001.accepts_arguments, VIEW_001.given_requirements, VIEW_001.run_at_root, VIEW_001.exit_status; checks RequirementView.selectGiven_eq_ok, RequirementView.pairwise_firstOccurrences
    def test_shows_the_given_requirements_once_in_order(self) -> None:
        result = show(self.project, "FIX_001", "ALT_001", "FIX_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        headers = [line for line in result.stdout.splitlines() if line and not line.startswith(" ")]
        self.assertEqual(headers, ["FIX_001: Two things", "ALT_001: Something else"])

    # kukw: tests VIEW_001.summary, VIEW_001.criterion_shown, VIEW_001.pattern_sentence, VIEW_001.spec_links, VIEW_001.test_links, VIEW_001.implementation_links, VIEW_001.words, VIEW_001.words_shown, TRACE_007.written_words, VIEW_001.formal_definitions, VIEW_001.reads_comments, VIEW_001.malformed_comment, VIEW_001.not_wrapped; checks RequirementView.mem_specLinks, RequirementView.testComments_ranges, RequirementView.implementationComments_ranges, RequirementView.mem_words, RequirementView.termOf_iff, RequirementView.wordComments_ranges, RequirementView.testComments_malformed
    def test_shows_a_requirement_with_its_criteria_and_links(self) -> None:
        result = show(self.project, "FIX_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertEqual(
            result.stdout,
            """\
FIX_001: Two things
  Criteria: 1 proved, 1 tested
  Missing links: 0

  The system shall do two things.

  FIX_001.first: proved
    The first thing holds.
    WHEN the first thing is asked for, THE SYSTEM SHALL do the first thing
    Formalized by:
      first_holds, in Specs.Fix
        The first thing holds for every number.
        ∀ n : Nat, firstThing n = n
      Leader.elected_once, in Specs.Leader
        □ (∀ n, (⟨ elect n ⟩ → ⌜ ¬ leader n ⌝))
    Words of the propositions:
      firstThing: represents no term
        followed at src/impl.py:1-2
      Leader.elect: represents no term
        followed at src/impl.py:3-4
      Leader.leader: represents leading
        followed at src/impl.py:7-8
    Implemented at:
      src/impl.py:1-2; follows firstThing
      src/impl.py:3-4; follows Leader.elect

  FIX_001.second: tested
    The second thing is done.
    IF the second thing goes wrong, THEN THE SYSTEM SHALL report it
    Tested at:
      tests/test_fix.py:1-2; checks first_holds
""",
        )

    # A criterion at `modelChecked` is shown with the properties and the other
    # declarations of the Veil model that are linked to it inside the model,
    # such as an action, with its declaration as the model writes it. A term is
    # shown with the declaration that represents it, as the spec writes it, such as a
    # component of the state, by its name below the model. A property that writes no action
    # is implemented by the code of any action of its model.
    # kukw: tests TRACE_007.shows_implementation, VIEW_001.words, VIEW_001.words_shown, VIEW_001.summary, VIEW_001.criterion_shown, VIEW_001.formal_definitions, VIEW_001.spec_links, VIEW_001.missing_links, VIEW_001.links_shown, VIEW_001.term_shown, VIEW_001.terms_shown, VIEW_001.term_links, VIEW_001.term_implementations, VIEW_001.pattern_sentence, REQ_007.accepts_term, REQ_007.readable, TRACE_006.links, TRACE_005.component_name; checks RequirementView.mem_specLinks, RequirementView.mem_termLinks, RequirementView.mem_missing, RequirementView.termComments_ranges, MissingLinks.mem_unfollowedDeclarations, MissingLinks.mem_unusedDeclarations, Glossary.mem_reachedTerms, Glossary.reachedTerms_nodup
    def test_shows_the_declarations_of_a_model(self) -> None:
        result = show(self.project, "ALT_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertEqual(
            result.stdout,
            """\
ALT_001: Something else
  Criteria: 1 modelChecked, 1 untested
  Missing links: 2

  The system shall do something else.

  Terms:
    thing
      what the system does
    other_thing, shown as something else
      a thing other than the first two
      Represented by:
        Other, in Specs.Leader
          What is not the first two.
          public structure Other where
            /-- Its number. -/
            number : Nat
            other : number > 2
      Missing: no implementation follows Other with `follows`
    a_model, shown as a model
      what a spec states
      Represented by:
        Leader.Leaders, in Specs.Leader
          ghost function Leaders : Type := { n : node // leader n }
      Implemented at:
        src/impl.py:5-6; follows Leader.Leaders
    leading
      said of what is elected
      Represented by:
        Leader.leader, in Specs.Leader
          relation leader : node → Bool
      Implemented at:
        src/impl.py:7-8; follows Leader.leader

  ALT_001.done: untested
    Something else is done.
    THE SYSTEM SHALL do something else

  ALT_001.checked: modelChecked
    A model checks it.
    THE SYSTEM SHALL do what a model states of what is leading
    Formalized by:
      Leader.single_leader, in Specs.Leader
        leader N ∧ leader M → N = M
      Leader.elect, in Specs.Leader
        action elect (n : node) {
          require ∀ m, ¬ leader m
          leader n := true
        }
    Words of the propositions:
      Leader.leader: represents leading
        followed at src/impl.py:7-8
    Implemented at:
      src/impl.py:3-4; follows Leader.elect
    Missing: no proposition that formalizes it uses the declaration of a model
""",
        )

    # `kukw check-links` takes the name of a component of the state as a declaration of
    # the formal base too, and as one that the proposition of the criterion uses.
    # kukw: tests TRACE_005.component_name, TRACE_007.declaration_use, TRACE_007.unfollowed_declaration
    def test_code_follows_a_component_of_the_state(self) -> None:
        result = subprocess.run([str(KUKW), "check-links"], cwd=self.project, capture_output=True, text=True, env=clean_env())
        self.assertIn("term a_model", result.stdout)
        self.assertNotIn("leading", result.stdout)
        self.assertNotIn("Leader.leader", result.stdout)

    # kukw: tests VIEW_001.all_requirements, VIEW_001.withdrawn, VIEW_001.criterion_shown; checks RequirementView.selectAll_perm, RequirementView.selectAll_pairwise
    def test_all_in_the_order_of_the_ids(self) -> None:
        result = show(self.project, "--all")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        headers = [line for line in result.stdout.splitlines() if line and not line.startswith(" ")]
        self.assertEqual(headers, ["ALT_001: Something else", "FIX_001: Two things", "FIX_002: withdrawn"])
        self.assertIn("FIX_002: withdrawn\n  Replaced by FIX_001, which covers it.\n", result.stdout)
        self.assertIn("  ALT_001.done: untested\n", result.stdout)
        self.assertIn("  Criteria: 1 modelChecked, 1 untested\n", result.stdout)

    # kukw: tests VIEW_001.withdrawn
    def test_a_withdrawn_requirement(self) -> None:
        result = show(self.project, "FIX_002")
        self.assertEqual((result.returncode, result.stdout, result.stderr), (0, "FIX_002: withdrawn\n  Replaced by FIX_001, which covers it.\n", ""))

    # kukw: tests VIEW_001.undeclared_id; checks RequirementView.selectGiven_eq_error
    def test_an_id_that_is_not_declared(self) -> None:
        result = show(self.project, "FIX_001", "FIX_009", "NOPE_001", "FIX_009")
        self.assertEqual(
            (result.returncode, result.stdout, result.stderr),
            (
                1,
                "",
                "kukw show-requirements: FIX_009 is neither a declared nor a withdrawn requirement\n"
                "kukw show-requirements: NOPE_001 is neither a declared nor a withdrawn requirement\n",
            ),
        )

    # kukw: tests VIEW_001.rejects_other_arguments
    def test_usage(self) -> None:
        for args in [(), ("--color",), ("--all", "FIX_001"), ("FIX_001", "--color", "--no-color"), ("FIX",), ("FIX_001.first",), ("--verbose", "FIX_001")]:
            with self.subTest(args=args):
                result = show(self.project, *args)
                self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
                self.assertIn("usage: kukw", result.stderr)
                self.assertIn("kukw show-requirements (<ID>... | --all) [--color | --no-color]", result.stderr)

    # kukw: tests VIEW_001.no_colors_elsewhere
    def test_no_colors_through_a_pipe(self) -> None:
        result = show(self.project, "FIX_001")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertNotIn("\x1b[", result.stdout)

    # kukw: tests VIEW_001.colors_on_terminal
    def test_colors_on_a_terminal(self) -> None:
        status, output = show_on_terminal(self.project, "FIX_001")
        self.assertEqual(status, 0, output)
        self.assertIn("\x1b[1mFIX_001: Two things\x1b[0m", output)
        self.assertIn("\x1b[1mCriteria:\x1b[0m 1 proved, 1 tested", output)
        self.assertIn("\x1b[36mWHEN\x1b[0m the first thing is asked for, \x1b[36mTHE SYSTEM SHALL\x1b[0m do the first thing", output)

    # kukw: tests VIEW_001.no_color_variable
    def test_no_colors_with_no_color(self) -> None:
        status, output = show_on_terminal(self.project, "FIX_001", NO_COLOR="1")
        self.assertEqual(status, 0, output)
        self.assertIn("FIX_001: Two things", output)
        self.assertNotIn("\x1b[", output)
        # An empty `NO_COLOR` does not turn the colors off.
        status, output = show_on_terminal(self.project, "FIX_001", NO_COLOR="")
        self.assertEqual(status, 0, output)
        self.assertIn("\x1b[", output)

    # kukw: tests VIEW_001.accepts_arguments, VIEW_001.all_requirements
    def test_an_option_given_twice(self) -> None:
        once = show(self.project, "--all", "--no-color")
        twice = show(self.project, "--no-color", "--all", "--all", "--no-color")
        self.assertEqual((twice.returncode, twice.stdout, twice.stderr), (once.returncode, once.stdout, once.stderr))
        self.assertEqual(once.returncode, 0, once.stderr)

    # kukw: tests VIEW_001.color_option
    def test_color_option(self) -> None:
        result = show(self.project, "--color", "FIX_001", NO_COLOR="1")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertIn("\x1b[1mFIX_001: Two things\x1b[0m", result.stdout)

    # kukw: tests VIEW_001.term_color
    def test_a_term_has_a_color_of_its_own(self) -> None:
        result = show(self.project, "--color", "ALT_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertIn("    \x1b[36mTHE SYSTEM SHALL\x1b[0m do \x1b[35msomething else\x1b[0m\n", result.stdout)

    # kukw: tests VIEW_001.no_color_option
    def test_no_color_option(self) -> None:
        status, output = show_on_terminal(self.project, "FIX_001", "--no-color")
        self.assertEqual(status, 0, output)
        self.assertIn("FIX_001: Two things", output)
        self.assertNotIn("\x1b[", output)


class OwnProjectTest(unittest.TestCase):
    """The cases that change the project, each in a project of its own, without the Veil model."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.package = write_project(self.project, model=False)

    @property
    def lib(self) -> Path:
        """The directory where the build of the fixture package writes its `.olean` files."""
        return self.package / ".lake" / "build" / "lib" / "lean"

    def build(self) -> None:
        lake(self.package, "build", "Requirements", "Specs")

    def assert_fails_with(self, stderr: str) -> None:
        """`kukw show-requirements FIX_001` exits with status 1, prints nothing on standard output, and `stderr` alone on standard error."""
        result = show(self.project, "FIX_001")
        self.assertEqual((result.returncode, result.stdout, result.stderr), (1, "", stderr))

    # A criterion at `proved` needs a spec, and once it has one, an implementation that
    # follows a function of its propositions. One at `tested` needs only a test.
    # kukw: tests VIEW_001.missing_links, VIEW_001.exit_status, VIEW_001.summary; checks RequirementView.mem_missing, RequirementView.mem_missing_of_tested, MissingLinks.mem_missingImplementations
    def test_missing_links(self) -> None:
        spec = self.package / "Specs" / "Fix.lean"
        source = spec.read_text(encoding="utf-8")
        no_spec = "    Missing: no spec links to it with `formalizes`\n"
        no_test = "    Missing: no test names it with `tests`\n"
        no_implementation = "    Missing: no implementation follows a predicate, a function or an action of its propositions with `follows`\n"
        (self.project / "tests" / "test_fix.py").write_text("def test_second(): pass\n", encoding="utf-8")
        (self.project / "src" / "impl.py").write_text("def first(): pass\n", encoding="utf-8")
        for text, missing in [
            ("module\n\npublic import Kukw.TraceLink\npublic import Requirements.Fix\n", no_spec),
            (source, no_implementation),
        ]:
            with self.subTest(missing=missing):
                spec.write_text(text, encoding="utf-8")
                self.build()
                result = show(self.project, "FIX_001")
                self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
                self.assertIn("  Missing links: 2\n", result.stdout)
                self.assertEqual([line + "\n" for line in result.stdout.splitlines() if line.startswith("    Missing: ")], [missing, no_test])

    # A term without a declaration is missing it when a criterion at `modelChecked` or
    # `proved` refers to it, also one of a requirement that is not shown. A term
    # that only a definition refers to, such as `thing`, needs none.
    # kukw: tests VIEW_001.missing_links, VIEW_001.summary; checks MissingLinks.mem_unrepresentedTerms, MissingLinks.mem_formalCriteria
    def test_a_term_without_a_declaration(self) -> None:
        requirement = self.package / "Requirements" / "Fix.lean"
        source = requirement.read_text(encoding="utf-8")
        self.build()
        unrepresented = "      Missing: no spec links a declaration to it with `formalizes`\n"
        other_thing = "    other_thing, shown as something else\n      a thing other than the first two\n"
        # `ALT_001` refers to `other_thing` at `untested`, and to `a_model` and `leading` at `modelChecked`.
        before = show(self.project, "ALT_001").stdout
        self.assertNotIn(other_thing + unrepresented, before)
        self.assertEqual(before.count(unrepresented), 2, before)
        requirement.write_text(
            source.replace(
                "public import Kukw.Requirement\n", "public import Kukw.Requirement\npublic import Requirements.Glossary\n"
            ).replace('shall "do the first thing"', 'shall "do {other_thing}"'),
            encoding="utf-8",
        )
        self.build()
        after = show(self.project, "ALT_001").stdout
        self.assertIn(other_thing + unrepresented, after)
        self.assertEqual(after.count(unrepresented), 3, after)
        missing = [int(text.split("  Missing links: ")[1].split("\n")[0]) for text in (before, after)]
        self.assertEqual(missing[1], missing[0] + 1)

    # A word without a term and without code is no missing link, also when no comments are read.
    # kukw: tests PROJ_002.not_set_reported, VIEW_001.missing_links, VIEW_001.words_shown
    def test_without_code(self) -> None:
        (self.project / "kukw.config.toml").unlink()
        self.build()
        result = show(self.project, "FIX_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertTrue(
            result.stdout.startswith("Read no trace link comments, because kukw.config.toml sets no `code`.\n\n"),
            result.stdout,
        )
        self.assertNotIn("Implemented at:", result.stdout)
        self.assertIn(
            "    Words of the propositions:\n      firstThing: represents no term, and no code follows it\n", result.stdout
        )
        self.assertIn("  Missing links: 2\n", result.stdout)
        self.assertIn("    Missing: no test names it with `tests`\n", result.stdout)

    # A constructor and a field that represent a term are shown themselves, and others as
    # their type. None of them shows that the criterion is implemented.
    # kukw: tests TRACE_007.written_words, TRACE_007.shows_implementation, VIEW_001.words
    def test_a_part_of_a_type_that_represents_a_term(self) -> None:
        (self.package / "Specs" / "Fix.lean").write_text(
            """\
module

public import Kukw.TraceLink
public import Requirements.Fix
public import Requirements.Glossary

public section

inductive Status where
  | waiting
  | shipped

structure Order where
  status : Status
  count : Nat

theorem first_holds (o : Order) (_ : o.status = .shipped) (_ : Status.waiting = .shipped) : o.count = 1 := by
  contradiction
formalizes thing with Status.shipped
formalizes other_thing with Order.status
formalizes FIX_001.first
  as ∀ o : Order, o.status = .shipped → Status.waiting = .shipped → o.count = 1 with first_holds
""",
            encoding="utf-8",
        )
        (self.project / "src" / "impl.py").write_text("# kukw: follows Status.shipped\nSHIPPED = 1\n", encoding="utf-8")
        self.build()
        result = show(self.project, "FIX_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertIn(
            """\
    Words of the propositions:
      Order: represents no term, and no code follows it
      Order.status: represents something else, and no code follows it
      Status.shipped: represents thing
        followed at src/impl.py:1-2
      Status: represents no term, and no code follows it
""",
            result.stdout,
        )
        self.assertIn("    Missing: no implementation follows a predicate, a function or an action", result.stdout)

    # kukw: tests PROJ_002.unreadable_file
    def test_a_file_that_is_not_utf8(self) -> None:
        self.build()
        (self.project / "tests" / "test_fix.py").write_bytes(b"\xff\xfe\n")
        result = show(self.project, "FIX_001")
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn("kukw show-requirements: cannot read tests/test_fix.py: it is not valid UTF-8", result.stderr)

    # kukw: tests PROJ_003.reads_last_build, PROJ_003.not_built
    def test_does_not_build(self) -> None:
        self.assert_fails_with(NOT_BUILT)
        self.assertFalse((self.lib / "Requirements.olean").exists())

    # kukw: tests VIEW_001.run_at_root, PROJ_003.not_built
    def test_a_root_module_is_not_built(self) -> None:
        lake(self.package, "build", "Requirements")
        self.assert_fails_with(NOT_BUILT)

    # kukw: tests PROJ_003.reads_last_build
    def test_reads_the_last_build(self) -> None:
        self.build()
        path = self.package / "Requirements" / "Fix.lean"
        path.write_text(path.read_text(encoding="utf-8").replace('"Two things"', '"Changed"'), encoding="utf-8")
        self.assertIn("FIX_001: Two things\n", show(self.project, "FIX_001").stdout)
        self.build()
        self.assertIn("FIX_001: Changed\n", show(self.project, "FIX_001").stdout)

    # kukw: tests VIEW_001.run_at_root, VIEW_001.missing_links
    def test_without_specs(self) -> None:
        (self.package / "lakefile.toml").write_text(
            LAKEFILE.format(packages=ROOT / ".lake" / "packages", root=ROOT), encoding="utf-8"
        )
        (self.package / "Specs.lean").unlink()
        shutil.rmtree(self.package / "Specs")
        lake(self.package, "build", "Requirements")
        result = show(self.project, "FIX_001", "ALT_001")
        self.assertEqual((result.returncode, result.stderr), (0, ""), result.stdout)
        self.assertIn("    Missing: no spec links to it with `formalizes`\n", result.stdout)
        self.assertIn("    Missing: no property of a Veil model is linked to it inside its model\n", result.stdout)
        self.assertNotIn("Formalized by:", result.stdout)

    # kukw: tests PROJ_003.lean_version
    def test_built_with_another_lean_version(self) -> None:
        self.build()
        write_header(self.lib / "Specs" / "Fix.olean", "4.0.0", "0" * 40)
        result = show(self.project, "FIX_001")
        self.assertEqual((result.returncode, result.stdout), (1, ""), result.stderr)
        self.assertIn(f"kukw was built with Lean {lean_version()}", result.stderr)
        self.assertIn("Lean 4.0.0", result.stderr)
        self.assertIn("must match", result.stderr)


if __name__ == "__main__":
    unittest.main()
