#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/ccgo-replay.XXXXXX")
trap 'rm -rf "$probe_dir"' EXIT
cat > "$probe_dir/ReplayProbe.lean" <<'LEAN'
module
import Lean
@[expose] public section
private def hiddenCount (n : Nat) : Nat := loop n
where
  loop : Nat → Nat
    | 0 => 0
    | n + 1 => loop n
private theorem hiddenCount_zero : hiddenCount 0 = 0 := by
  unfold hiddenCount
  rw [hiddenCount.loop]
public def replayAnswer : Nat := 42
public theorem replayAnswer_correct : replayAnswer = 42 := rfl
LEAN
cd "$probe_dir"
lean -o ReplayProbe.olean ReplayProbe.lean
cp "$root/scripts/lean/replay-sdk.lean" Check.lean
cat >> Check.lean <<'LEAN'

run_cmd liftM do
  let reference ← Lean.findOLean `Lean.Shell
  runSDKChecks [reference.toString, "ReplayProbe"]
LEAN
LEAN_PATH="$probe_dir" lean Check.lean
echo "Replay checks passed: exported equation lemmas retain private dependencies."
