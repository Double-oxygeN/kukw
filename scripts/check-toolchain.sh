#!/usr/bin/env bash
# Checks that `lean-toolchain` is identical to the `lean-toolchain` of the Veil
# revision pinned in `lake-manifest.json`, as required by decision 0001
# (docs/decisions/0001-align-lean-toolchain-with-veil.md), and that the formal
# package in `formal/` uses the same toolchain and the same dependency revisions
# as the root package, as required by decision 0003
# (docs/decisions/0003-keep-requirements-and-specs-in-a-formal-package.md).
set -euo pipefail

cd "$(dirname "$0")/.."

url=$(jq -r '.packages[] | select(.name == "veil") | .url' lake-manifest.json)
rev=$(jq -r '.packages[] | select(.name == "veil") | .rev' lake-manifest.json)
if [ -z "$url" ] || [ -z "$rev" ]; then
  echo "::error file=lake-manifest.json::No Veil package found in lake-manifest.json"
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C "$tmp" init -q
git -C "$tmp" fetch -q --depth 1 "$url" "$rev"
expected=$(git -C "$tmp" show FETCH_HEAD:lean-toolchain)
actual=$(cat lean-toolchain)

if [ "$expected" != "$actual" ]; then
  echo "::error file=lean-toolchain::lean-toolchain is '$actual', but Veil $rev uses '$expected'"
  exit 1
fi
echo "lean-toolchain matches Veil $rev: $actual"

formal=$(cat formal/lean-toolchain)
if [ "$formal" != "$actual" ]; then
  echo "::error file=formal/lean-toolchain::formal/lean-toolchain is '$formal', but lean-toolchain is '$actual'"
  exit 1
fi
echo "formal/lean-toolchain matches lean-toolchain"

# The formal package has the same git dependencies as the root package, with the
# same revisions (decision 0003).
revs='[.packages[] | select(.type == "git") | {name, rev}] | sort_by(.name)'
root_revs=$(jq -c "$revs" lake-manifest.json)
formal_revs=$(jq -c "$revs" formal/lake-manifest.json)
if [ "$root_revs" != "$formal_revs" ]; then
  echo "::error file=formal/lake-manifest.json::The git dependencies of formal/ or their revisions differ from lake-manifest.json; the formal package has the same git dependencies as the root package, so run 'lake update' in formal/ after changing them in the root package"
  diff <(jq "$revs" lake-manifest.json) <(jq "$revs" formal/lake-manifest.json) || true
  exit 1
fi
echo "The git dependencies of formal/ and their revisions match lake-manifest.json"
