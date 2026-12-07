#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/../.." && pwd)
probe_dir=$(mktemp -d "${TMPDIR:-/tmp}/ccgo-serialization.XXXXXX")
trap 'rm -rf "$probe_dir"' EXIT
cat > "$probe_dir/Probe.setup.json" <<'JSON'
{"name":"SerializationProbe","isModule":true,"options":{},"importArts":{},"dynlibs":[],"plugins":[]}
JSON
cat > "$probe_dir/SerializationProbe.lean" <<'LEAN'
module
public import Init
@[expose] public section
def serializationAnswer : Nat := 42
LEAN
lake env lean --run "$root/scripts/lean/serialize-module.lean" "$probe_dir/SerializationProbe.lean" "$probe_dir/SerializationProbe.olean" "$probe_dir/Probe.setup.json"
cat > "$probe_dir/Import.lean" <<'LEAN'
import SerializationProbe
example : serializationAnswer = 42 := rfl
LEAN
LEAN_PATH="$probe_dir" lean "$probe_dir/Import.lean"
cat > "$probe_dir/Wrong.lean" <<'LEAN'
module
public import Init
@[expose] public section
def invalid : Nat := True
LEAN
if lake env lean --run "$root/scripts/lean/serialize-module.lean" "$probe_dir/Wrong.lean" "$probe_dir/Wrong.olean" "$probe_dir/Probe.setup.json"; then
  echo "Invalid source was unexpectedly accepted."
  exit 1
fi
test ! -e "$probe_dir/Wrong.olean"
echo "Serialization checks passed: valid module imports, invalid source is rejected."
