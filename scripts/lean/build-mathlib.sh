#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
toolchain=$1
workspace=$2
pin="$root/web/lean-mathlib.json"
repository=$(node -p "JSON.parse(require('fs').readFileSync('$pin')).repository")
commit=$(node -p "JSON.parse(require('fs').readFileSync('$pin')).commit")
git init "$workspace"
git -C "$workspace" remote add origin "$repository"
git -C "$workspace" fetch --depth=1 origin "$commit"
git -C "$workspace" checkout --detach FETCH_HEAD
test "$(cat "$workspace/lean-toolchain")" = "$(node -p "JSON.parse(require('fs').readFileSync('$pin')).toolchain")"

# Lake's manifest, including transitive package revisions, is the dependency lock.
while IFS=$'\t' read -r name url revision; do
  target="$workspace/.lake/packages/$name"
  git init "$target"
  git -C "$target" remote add origin "$url"
  git -C "$target" fetch --depth=1 origin "$revision"
  git -C "$target" checkout --detach FETCH_HEAD
done < <(jq -r '.packages[] | [.name, .url, .rev] | @tsv' "$workspace/lake-manifest.json")
git -C "$workspace" apply "$root/scripts/lean/mathlib.patch"
node "$root/scripts/lean/prepare-mathlib.mjs" "$workspace"
export PATH="$toolchain/bin:$PATH"
cd "$workspace"
lake build Mathlib
