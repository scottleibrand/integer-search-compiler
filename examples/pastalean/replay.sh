#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?pass the path to a built PastaLean checkout}"
test "$(git rev-parse HEAD)" = 7152a4c2a3f7f14e247783480cb1b391dc457183
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/{Generated,Check,Broken}.lean "$tmp"/{proof,negative}.log; rmdir "$tmp"' EXIT
.venv/bin/pastalean translate "$here/../veripy/delayed.py" --no-check -o "$tmp/Generated.lean"
diff -u "$here/Generated.lean" "$tmp/Generated.lean"
cat "$tmp/Generated.lean" "$here/Proof.lean" > "$tmp/Check.lean"
lake env lean "$tmp/Check.lean" | tee "$tmp/proof.log"
grep -F "PairProof.sorted_ok' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/proof.log" >/dev/null
sed 's/fast #\[xs, ys, \[limit-7\]\]/fast #[xs, ys, [limit-6]]/' "$tmp/Check.lean" > "$tmp/Broken.lean"
if lake env lean "$tmp/Broken.lean" >"$tmp/negative.log" 2>&1; then
  echo "Wrong threshold was accepted" >&2
  exit 1
fi
grep -q 'error' "$tmp/negative.log"
echo 'Wrong threshold rejected'
