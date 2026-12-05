#!/usr/bin/env bash
# Checks that `lean-toolchain` is identical to the `lean-toolchain` of the Veil
# revision pinned in `lake-manifest.json`, as required by decision 0001
# (docs/decisions/0001-align-lean-toolchain-with-veil.md).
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
