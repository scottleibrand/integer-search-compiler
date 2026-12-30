#!/usr/bin/env bash
# Run serially. Each Lean backend may use several GiB.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "${1:?PastaLean checkout required}"
test "$(git rev-parse HEAD)" = 7152a4c2a3f7f14e247783480cb1b391dc457183
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/*.py "$tmp"/*.lean "$tmp"/*.log; rmdir "$tmp"' EXIT
check() {
    local name=$1 theorem=$2
    shift 2
    .venv/bin/pastalean translate "$tmp/$name.py" --no-check -o "$tmp/$name.lean"
    diff -u "$src/$name.lean" "$tmp/$name.lean"
    cat "$tmp/$name.lean" "$@" > "$tmp/Combined.lean"
    lake env lean "$tmp/Combined.lean" | tee "$tmp/$name.log"
    grep -F "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/$name.log"
}
cat "$src/../../veripy/delayed.py" "$src/optimized.py" "$src/dispatch.py" > "$tmp/Pair.py"
check Pair PairProof.dispatch_ok "$src/../Proof.lean" "$src/Guard.lean"
cp "$src/Euler.py" "$tmp/Euler.py"
check Euler EulerProof.all_ok "$src/EulerProof.lean"
