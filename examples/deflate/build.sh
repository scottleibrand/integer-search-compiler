#!/usr/bin/env bash
# Run from a fresh work directory with Lean 4.38.0-rc2 available.
set -euo pipefail
demo=$(cd "$(dirname "$0")" && pwd)
test ! -e zip || { echo "Use a fresh directory" >&2; exit 1; }
git init -q zip
cd zip
git fetch --depth 1 https://github.com/kim-em/lean-zip 0ec87527f685364142e677fd0f1793ee2d92cbfc
git checkout --detach FETCH_HEAD
cp "$demo"/../../isc/{Segment,Bridge}.lean "$demo"/{Trial,Audit,Bench,Timing,Upstream}.lean .
cat >>lakefile.lean <<'LAKE'

lean_lib Bridge
lean_lib Segment
lean_lib Trial
lean_lib Audit
lean_exe blocks where
  root := `Bench
lean_exe timing where
  root := `Timing
LAKE
lake build blocks Audit timing
python3 "$demo/check.py"
