#!/usr/bin/env python3
"""Checks that a release tag matches the version that `kukw --version` prints.

Usage: check-release-tag.py <tag> <output of kukw --version>

The tag has the form `vX.Y.Z`, without a pre-release or build suffix, and the
output is `kukw X.Y.Z` with the same version. So a tag on a commit whose
version still ends in `-dev` is rejected. Prints an error and exits with
status 1 when they do not match, and with status 2 when it is called with the
wrong number of arguments.
"""

from __future__ import annotations

import re
import sys

TAG = re.compile(r"v(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)")


def check(tag: str, output: str) -> str | None:
    """Return an error message, or `None` when `tag` matches `output`."""
    if not TAG.fullmatch(tag):
        return f"The tag '{tag}' does not have the form vX.Y.Z"
    expected = f"kukw {tag[1:]}"
    actual = output.strip()
    if actual != expected:
        return f"The tag '{tag}' does not match the output of kukw --version: expected '{expected}', got '{actual}'"
    return None


def main(args: list[str]) -> int:
    if len(args) != 2:
        print("usage: check-release-tag.py <tag> <output of kukw --version>", file=sys.stderr)
        return 2
    tag, output = args
    error = check(tag, output)
    if error is not None:
        print(f"::error::{error}")
        return 1
    print(f"The tag '{tag}' matches the output of kukw --version")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
