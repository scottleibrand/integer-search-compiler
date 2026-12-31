#!/usr/bin/env bash
# From a disposable Vitess checkout. Use an empty output directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=${1:?Absolute path to new work directory}
[[ "$root" == /* ]]
test "$(git rev-parse HEAD)" = f417c082a765cd6a23df714ae515bb93d16c0afb
test -z "$(git status --porcelain)"
export GOMAXPROCS=4
mkdir "$root"
git worktree add --detach "$root/vt" HEAD
mkdir "$root/lazy"
cp "$src"/{compare.py,confirm.py,confirm.sh,tests.sh,summary.py,untouched.go,extend.py,pairs.py,micro.sh,pool_bench_test.go,demand.patch} "$root/lazy/"
cp "$src/make_input.py" "$root/lazy/"
cd "$root/lazy"
curl -fsSL https://d37ci6vzurychx.cloudfront.net/trip-data/yellow_tripdata_2024-01.parquet -o 01.parquet
python3 make_input.py
echo '4a32b3f02f716d52e265b84dd6b60886dd7a8bc6651ac966ed97144486f956e0  rows.bin' | sha256sum -c
cd ../vt
git apply "$src/controls/vitess.patch"
d=go/vt/mysqlctl/s3backupstorage
name=github.com/aws/aws-sdk-go-v2/feature/s3/transfermanager
go build -o ../lazy/link "$src/server.go"
printf '{"Replace":{"%s":"%s"}}' "$PWD/$d/link_test.go" "$src/controls/link_test.go" >../lazy/test.json
pair(){
  local m=$1 dest=$2 baseline=$3 candidate=$4 version=$5
  cp go.mod "$m.mod"
  cp go.sum "$m.sum"
  if [[ $version != v0.6.8 ]];then go get -modfile="$m.mod" "$name@$version";fi
  go test -modfile="$m.mod" -overlay=../lazy/test.json -c -o "../lazy/client-$baseline" "./$d"
  local dm
  dm=$(go list -modfile="$m.mod" -m -f '{{.Dir}}' "$name")
  cp -R "$dm" "../lazy/$dest"
  chmod -R u+w "../lazy/$dest"
  (cd "../lazy/$dest" && patch -p4 < ../demand.patch)
  go mod edit -modfile="$m.mod" -replace="$name=../lazy/$dest"
  go test -modfile="$m.mod" -overlay=../lazy/test.json -c -o "../lazy/client-$candidate" "./$d"
}
pair lazy tm stock lazy v0.6.8
pair latest current upstream patched v0.6.13
bash ../lazy/tests.sh
(cd ../lazy && REPEATS=4 python3 compare.py upstream patched > current.csv && python3 compare.py stock lazy > pinned.csv && python3 summary.py current.csv pinned.csv > results.csv)
bash ../lazy/confirm.sh
(cd ../lazy && python3 pairs.py > paired.csv)
bash ../lazy/micro.sh | tee ../lazy/micro.log
