#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:?PastaLean checkout}"
test "$(git rev-parse HEAD)" = 7152a4c2a3f7f14e247783480cb1b391dc457183
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/*.lean "$tmp"/*.py "$tmp"/*.log; rmdir "$tmp"' EXIT
cat "$src/../../../veripy/delayed.py" "$src/../optimized.py" "$src/../dispatch.py" "$src/routes.py" > "$tmp/Routes.py"
cat "$src/../Euler.py" "$src/numeric.py" > "$tmp/Numeric.py"
for f in Routes Numeric; do
  .venv/bin/pastalean translate "$tmp/$f.py" --no-check -o "$tmp/$f.lean"
  diff -u "$src/$f.lean" "$tmp/$f.lean"
done
{
  cat "$tmp/Routes.lean" "$src/../../Proof.lean" "$src/../Guard.lean"
  sed '/^import /d' "$tmp/Numeric.lean"
  cat "$src/../EulerProof.lean" "$src/Compose.lean" "$src/PairRoute.lean" "$src/NumberRoute.lean"
} > "$tmp/Check.lean"
lake env lean "$tmp/Check.lean" | tee "$tmp/out.log"
for th in numeric_verified routes_verified twice_verified; do
  grep -F "'$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/out.log"
done
