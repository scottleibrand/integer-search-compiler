set -eu
d=go/vt/mysqlctl/s3backupstorage
git show f417c082a765cd6a23df714ae515bb93d16c0afb:$d/s3.go >../lazy/untouched_s3.go
git show f417c082a765cd6a23df714ae515bb93d16c0afb:$d/s3_test.go >../lazy/untouched_s3_test.go
printf '{"Replace":{"%s":"%s","%s":"%s","%s":"%s"}}' "$PWD/$d/link_test.go" "$PWD/../lazy/untouched.go" "$PWD/$d/s3.go" "$PWD/../lazy/untouched_s3.go" "$PWD/$d/s3_test.go" "$PWD/../lazy/untouched_s3_test.go" >../lazy/confirm.json
cp latest.mod unmodified.mod
cp latest.sum unmodified.sum
go mod edit -modfile=unmodified.mod -dropreplace=github.com/aws/aws-sdk-go-v2/feature/s3/transfermanager
go test -modfile=unmodified.mod -overlay=../lazy/confirm.json -c -o ../lazy/client-unchanged ./$d
go test -modfile=latest.mod -overlay=../lazy/confirm.json -c -o ../lazy/client-final ./$d
cd ../lazy
python3 confirm.py > confirm.csv
python3 extend.py >> confirm.csv
python3 summary.py confirm.csv > confirmed.csv
cat confirmed.csv
