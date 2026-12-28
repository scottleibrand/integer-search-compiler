#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
{
  cat Spec.lean Interval.lean
  for name in Blue Red; do
    echo "namespace $name"
    cat "$name.lean"
    echo "end $name"
  done
  cat Reuse.lean
} | lean -j2 -DwarningAsError=true --stdin
