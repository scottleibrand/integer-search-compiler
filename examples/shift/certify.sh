set -eu
root=${1:-../..}
{
  cat Spec.lean Interval.lean
  sed '/^import Std/d' "$root/finite/RankTail.lean"
  echo 'namespace ShiftCI'
  cat "$root/isc/RankPrefix.lean"
  echo 'end ShiftCI'
  cat Coverage.lean
} | lean -j2 -DwarningAsError=true --stdin
