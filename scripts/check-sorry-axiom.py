#!/usr/bin/env python3
"""Check that every `sorry` and `admit` is tracked and that there is no `axiom`.

This implements the rules for specs and proofs in CONTRIBUTING.md
(CONTRIBUTING.md#rules-for-specs-and-proofs):

- A `sorry`, `admit` or `sorryAx` is tracked when a comment on the same line,
  or on a comment-only line directly above, contains `TODO(#123)` or
  `TODO(#123, #456)`, and every referenced number is an open Issue (not a pull
  request). For a comment of several lines above, only its last line counts.
- There is no `axiom`.

Occurrences inside comments, character literals and the text of string
literals are ignored. Only whole tokens count, so `sorry'` or `axioms` do not
match. A string is lexed as interpolated, with its `{...}` parts as code, when
the code token before it is `s!`, `m!`, `f!`, `throwError`, `println!` or the
`]` of `trace[...]`. The `{...}` parts of every other string are also searched
for the keywords, for macros such as `throwErrorAt ref "..."`; there, a keyword
after a nested string literal inside `{...}` is missed.

By default, all Lean files tracked by git are checked. Issue states are read
from GitHub with `gh api`; the repository is taken from `GITHUB_REPOSITORY`,
or from `gh repo view` when that is not set.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable

KEYWORDS = ("sorry", "admit", "sorryAx", "axiom")
# A keyword as a whole token inside the `{...}` part of a string.
KEYWORD_RE = re.compile(r"(?<![\w'!?.`«])(sorryAx|sorry|admit|axiom)(?![\w'!?])")
TODO_RE = re.compile(r"TODO\((#\d+(?:,\s*#\d+)*)\)")
# Code tokens after which a string literal is interpolated. `trace]` stands for
# the `]` that closes `trace[...]` or `trace_goal[...]`.
INTERPOLATING_TOKENS = ("s!", "m!", "f!", "throwError", "println!", "trace]")
TRACE_MACROS = ("trace", "trace_goal")


@dataclass
class Line:
    """What the lexer found on one line of a file."""

    tokens: list[str] = field(default_factory=list)
    comments: list[str] = field(default_factory=list)
    has_code: bool = False


def is_ident_start(c: str) -> bool:
    return c.isalpha() or c == "_"


def is_ident_rest(c: str) -> bool:
    return c.isalnum() or c in "_'!?"


def lex(text: str) -> list[Line]:
    """Split Lean source into keyword tokens and comment text, per line.

    Handles nested block comments (`/- -/`, `/-- -/`, `/-! -/`), line comments,
    string literals (including raw strings and the code inside `{}` of
    interpolated strings), character literals and `«»` identifiers.
    """
    lines = [Line() for _ in range(text.count("\n") + 1)]
    n = len(text)
    i = 0
    row = 0
    # Each entry is the closing brace depth of an interpolated string that is
    # waiting for its `{...}` code part to end.
    interp_stack: list[int] = []
    brace_depth = 0
    # The last code token, ignoring comments, and the token before each open `[`.
    last = ""
    bracket_stack: list[str] = []

    def advance_to(j: int) -> None:
        nonlocal i, row
        row += text.count("\n", i, j)
        i = j

    def add_comment(start: int, end: int) -> None:
        r = row
        for k, part in enumerate(text[start:end].split("\n")):
            lines[r + k].comments.append(part)

    def read_string(j: int, interpolated: bool) -> int | None:
        """Read a string body starting after the opening quote at `j`.

        Returns the index after the closing quote, or `None` if the string is
        interrupted by an interpolation `{`, in which case the index of the
        code after `{` is stored in `pending`.
        """
        nonlocal pending
        while j < n:
            c = text[j]
            if c == "\\":
                j += 2
            elif c == '"':
                return j + 1
            elif interpolated and c == "{":
                pending = j + 1
                return None
            else:
                j += 1
        return n

    def scan_braces(start: int, end: int) -> None:
        """Find keywords in the `{...}` parts of the string body `text[start:end]`."""
        depth = 0
        segment = start
        j = start
        while j < end:
            c = text[j]
            if c == "\\":
                j += 2
                continue
            if c == "{":
                if depth == 0:
                    segment = j + 1
                depth += 1
            elif c == "}" and depth > 0:
                depth -= 1
                if depth == 0:
                    for m in KEYWORD_RE.finditer(text, segment, j):
                        lines[row + text.count("\n", i, m.start())].tokens.append(m.group(1))
            j += 1

    pending = 0
    while i < n:
        c = text[i]
        if c == "\n":
            advance_to(i + 1)
        elif c.isspace():
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = n if end == -1 else end
            add_comment(i, end)
            advance_to(end)
        elif text.startswith("/-", i):
            depth = 0
            j = i
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            add_comment(i, j)
            advance_to(j)
        elif c == "}" and interp_stack and interp_stack[-1] == brace_depth:
            # The code part of an interpolated string ends; its string resumes.
            interp_stack.pop()
            lines[row].has_code = True
            end = read_string(i + 1, interpolated=True)
            if end is None:
                interp_stack.append(brace_depth)
                last = "{"
                advance_to(pending)
            else:
                last = '"'
                advance_to(end)
        elif c == '"' or (c == "r" and re.match(r'r#*"', text[i:i + 64])):
            lines[row].has_code = True
            if c == "r":
                m = re.match(r'r(#*)"', text[i:])
                assert m is not None
                close = '"' + m.group(1)
                end = text.find(close, i + m.end())
                last = '"'
                advance_to(n if end == -1 else end + len(close))
            else:
                interpolated = last.split(".")[-1] in INTERPOLATING_TOKENS
                end = read_string(i + 1, interpolated)
                if end is None:
                    interp_stack.append(brace_depth)
                    last = "{"
                    advance_to(pending)
                else:
                    if not interpolated:
                        # Other macros, such as `throwErrorAt`, may interpolate it too.
                        scan_braces(i + 1, end - 1)
                    last = '"'
                    advance_to(end)
        elif c == "'" and (i == 0 or not is_ident_rest(text[i - 1])):
            lines[row].has_code = True
            m = re.match(r"'(\\(x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", text[i:])
            last = "'"
            i += m.end() if m else 1
        elif c == "«":
            lines[row].has_code = True
            end = text.find("»", i)
            last = "«»"
            advance_to(n if end == -1 else end + 1)
        elif is_ident_start(c):
            lines[row].has_code = True
            j = i + 1
            while j < n and (is_ident_rest(text[j]) or (text[j] == "." and j + 1 < n and is_ident_start(text[j + 1]))):
                j += 1
            word = text[i:j]
            # A name literal such as `sorry is not a use of the keyword.
            if word in KEYWORDS and not (i > 0 and text[i - 1] == "`"):
                lines[row].tokens.append(word)
            last = word
            i = j
        else:
            lines[row].has_code = True
            if c == "{":
                brace_depth += 1
            elif c == "}":
                brace_depth -= 1
            if c == "[":
                bracket_stack.append(last)
            if c == "]" and bracket_stack and bracket_stack.pop().split(".")[-1] in TRACE_MACROS:
                last = "trace]"
            else:
                last = c
            i += 1
    return lines


def todo_refs(comments: list[str]) -> list[int]:
    refs: list[int] = []
    for comment in comments:
        for m in TODO_RE.finditer(comment):
            refs.extend(int(ref.strip().lstrip("#")) for ref in m.group(1).split(","))
    return refs


@dataclass
class Finding:
    path: str
    line: int
    message: str


def check_file(path: str, text: str, issue_state: Callable[[int], str | None]) -> list[Finding]:
    findings: list[Finding] = []
    lines = lex(text)
    for index, line in enumerate(lines):
        number = index + 1
        for token in dict.fromkeys(line.tokens):
            if token == "axiom":
                findings.append(Finding(path, number, "`axiom` is not allowed in Kukw's own code; state the assumption in the spec instead"))
                continue
            refs = todo_refs(line.comments)
            if not refs and index > 0 and not lines[index - 1].has_code:
                refs = todo_refs(lines[index - 1].comments)
            if not refs:
                findings.append(Finding(path, number, f"`{token}` is not tracked: add a comment `TODO(#123)` on the same line, or on a comment-only line directly above (the last line of a comment of several lines), referencing an open Issue"))
                continue
            for ref in dict.fromkeys(refs):
                problem = issue_state(ref)
                if problem is not None:
                    findings.append(Finding(path, number, f"`{token}` is tracked by #{ref}, but {problem}"))
    return findings


class GitHubIssues:
    """Looks up Issues with `gh api` and caches the result."""

    def __init__(self, repo: str | None) -> None:
        self.repo = repo
        self.cache: dict[int, str | None] = {}

    def __call__(self, number: int) -> str | None:
        if number not in self.cache:
            self.cache[number] = self.lookup(number)
        return self.cache[number]

    def lookup(self, number: int) -> str | None:
        if self.repo is None:
            self.repo = os.environ.get("GITHUB_REPOSITORY") or run_gh(["repo", "view", "--json", "nameWithOwner", "--jq", ".nameWithOwner"]).strip()
        try:
            result = subprocess.run(["gh", "api", f"repos/{self.repo}/issues/{number}"], capture_output=True, text=True)
        except FileNotFoundError:
            raise SystemExit("error: the GitHub CLI `gh` is required to check Issue states")
        if result.returncode != 0:
            if "Not Found" in result.stdout + result.stderr:
                return "it does not exist"
            raise SystemExit(f"error: could not read #{number} from GitHub: {result.stderr.strip()}")
        issue = json.loads(result.stdout)
        if "pull_request" in issue:
            return "it is a pull request, not an Issue"
        if issue.get("state") != "open":
            return "the Issue is closed"
        return None


class IssueStatesFile:
    """Reads Issue states from a JSON file, for testing this script.

    The file maps Issue numbers to "open", "closed" or "pull_request".
    """

    def __init__(self, path: str) -> None:
        with open(path, encoding="utf-8") as f:
            self.states = {int(k): v for k, v in json.load(f).items()}

    def __call__(self, number: int) -> str | None:
        state = self.states.get(number)
        if state is None:
            return "it does not exist"
        if state == "pull_request":
            return "it is a pull request, not an Issue"
        if state != "open":
            return "the Issue is closed"
        return None


def run_gh(args: list[str]) -> str:
    try:
        result = subprocess.run(["gh", *args], capture_output=True, text=True)
    except FileNotFoundError:
        raise SystemExit("error: the GitHub CLI `gh` is required to check Issue states")
    if result.returncode != 0:
        raise SystemExit(f"error: gh {' '.join(args)} failed: {result.stderr.strip()}")
    return result.stdout


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("files", nargs="*", help="Lean files to check (default: all Lean files tracked by git)")
    parser.add_argument("--repo", help="GitHub repository as OWNER/NAME (default: GITHUB_REPOSITORY or the current repository)")
    parser.add_argument("--issue-states", metavar="FILE", help=argparse.SUPPRESS)
    args = parser.parse_args()

    root = Path(__file__).resolve().parent.parent
    if args.files:
        files = args.files
    else:
        out = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "*.lean"], capture_output=True, text=True, check=True).stdout
        files = [str(root / f) for f in out.split("\0") if f]

    issue_state = IssueStatesFile(args.issue_states) if args.issue_states else GitHubIssues(args.repo)
    findings: list[Finding] = []
    for file in files:
        path = Path(file)
        try:
            display = str(path.resolve().relative_to(root))
        except ValueError:
            display = file
        findings.extend(check_file(display, path.read_text(encoding="utf-8"), issue_state))

    for f in findings:
        print(f"::error file={f.path},line={f.line}::{f.message}", flush=True)
    if findings:
        print(f"{len(findings)} problem(s) found in {len(files)} Lean file(s)", file=sys.stderr)
        return 1
    print(f"No untracked sorry or admit, and no axiom, in {len(files)} Lean file(s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
