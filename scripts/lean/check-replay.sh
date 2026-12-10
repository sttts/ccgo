#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/ccgo-replay.XXXXXX")
trap 'rm -rf "$probe_dir"' EXIT
cat > "$probe_dir/ReplayProbe.lean" <<'LEAN'
module
import Lean
public structure HiddenSet (α) [BEq α] where
  private mk ::
  private rep : Array α
  deriving Inhabited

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

unsafe def runReplayNegativeChecks : IO Unit := do
  let parts ← readParts (← Lean.findOLean `ReplayProbe)
  let some (source, _) := parts.back? | throw <| IO.userError "Missing private source."
  let owned := source.constants.foldl
    (fun (map : Std.HashMap Name ConstantInfo) (info : ConstantInfo) => map.insert info.name info) {}
  let some (.defnInfo answer) := owned[`replayAnswer]? | throw <| IO.userError "Missing definition."

  -- A changed exported value or signature must fail even though abstraction is permitted.
  let wrongType : ConstantInfo := .axiomInfo {
    name := answer.name
    levelParams := answer.levelParams
    type := mkConst `Bool
    isUnsafe := false
  }
  for bad in [ConstantInfo.defnInfo { answer with value := mkNatLit 0 }, wrongType] do
    let rejected ← try checkExport bad (.defnInfo answer); pure false catch _ => pure true
    unless rejected do throw <| IO.userError "Accepted a changed browser declaration."

  -- Replaying actual proof bodies must reject a forged proof, independently of its public view.
  let some (.thmInfo proofInfo) := owned[`replayAnswer_correct]? | throw <| IO.userError "Missing theorem."
  let forged := owned.insert proofInfo.name (.thmInfo { proofInfo with value := mkConst `True.intro })
  let target ← importModules source.imports {} (level := .private)
  let rejected ← try discard <| target.replay forged; pure false catch _ => pure true
  unless rejected do throw <| IO.userError "Accepted a forged proof body."

run_cmd liftM runReplayNegativeChecks
LEAN
LEAN_PATH="$probe_dir" lean Check.lean
echo "Replay checks passed: private dependencies and abstract constructors; changed exports and forged proofs rejected."
