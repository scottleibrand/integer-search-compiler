#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:?PastaLean checkout}"
test "$(git rev-parse HEAD)" = 7152a4c2a3f7f14e247783480cb1b391dc457183
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/*.lean "$tmp"/*.log; rmdir "$tmp"' EXIT
.venv/bin/pastalean translate "$src/kernel.py" --no-check -o "$tmp/Kernel.lean"
diff -u "$src/Kernel.lean" "$tmp/Kernel.lean"
cat "$tmp/Kernel.lean" "$src/../compose/Compose.lean" "$src/Slice.lean" "$src/Proof.lean" >"$tmp/Check.lean"
lake env lean "$tmp/Check.lean" | tee "$tmp/out.log"
grep -F "'WrapProof.verified' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/out.log"
