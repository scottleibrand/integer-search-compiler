#!/usr/bin/env bash
# Run after confirm.sh from the disposable Vitess worktree.
set -euo pipefail
n=github.com/aws/aws-sdk-go-v2/feature/s3/transfermanager
orig=$(go list -modfile=unmodified.mod -m -f '{{.Dir}}' "$n")
cp unmodified.mod microbase.mod
cp unmodified.sum microbase.sum
base=$(mktemp -d "$PWD/../lazy/stock.XXXXXXXX")
cp -R "$orig/." "$base/"
chmod -R u+w "$base"
go mod edit -modfile=microbase.mod -replace="$n=$base"
for m in microbase latest; do
  d=$(go list -modfile="$m.mod" -m -f '{{.Dir}}' "$n")
  printf '{"Replace":{"%s":"%s"}}' "$d/pool_bench_test.go" "$PWD/../lazy/pool_bench_test.go" >../lazy/micro.json
  echo "$m"
  go test -modfile="$m.mod" -overlay=../lazy/micro.json "$n" -run '^$' -bench '^BenchmarkPoolDemand$' -count=3 -benchtime=300ms
done
