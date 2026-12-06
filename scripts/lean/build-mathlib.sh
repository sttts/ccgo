#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
toolchain=$1
workspace=$2
pin="$root/web/lean-mathlib.json"
repository=$(node -p "JSON.parse(require('fs').readFileSync('$pin')).repository")
commit=$(node -p "JSON.parse(require('fs').readFileSync('$pin')).commit")
checkout_pin() {
  local target=$1 url=$2 revision=$3
  if [[ ! -d "$target/.git" ]]; then
    git init "$target"
    git -C "$target" remote add origin "$url"
  fi
  if ! git -C "$target" rev-parse --verify HEAD >/dev/null 2>&1; then
    git -C "$target" fetch --depth=1 origin "$revision"
    git -C "$target" checkout --detach FETCH_HEAD
  fi
  test "$(git -C "$target" rev-parse HEAD)" = "$revision"
}
checkout_pin "$workspace" "$repository" "$commit"
test "$(cat "$workspace/lean-toolchain")" = "$(node -p "JSON.parse(require('fs').readFileSync('$pin')).toolchain")"

# Lake's manifest, including transitive package revisions, is the dependency lock.
while IFS=$'\t' read -r name url revision; do
  target="$workspace/.lake/packages/$name"
  checkout_pin "$target" "$url" "$revision"
done < <(jq -r '.packages[] | [.name, .url, .rev] | @tsv' "$workspace/lake-manifest.json")
if git -C "$workspace" apply --check "$root/scripts/lean/mathlib.patch"; then
  git -C "$workspace" apply "$root/scripts/lean/mathlib.patch"
else
  git -C "$workspace" apply --reverse --check "$root/scripts/lean/mathlib.patch"
fi
node "$root/scripts/lean/prepare-mathlib.mjs" "$workspace"
export PATH="$toolchain/bin:$PATH"
cd "$workspace"
lake build Mathlib
