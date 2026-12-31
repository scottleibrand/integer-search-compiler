set -eu
n=github.com/aws/aws-sdk-go-v2/feature/s3/transfermanager
for m in lazy latest;do
 echo "$m"
 go test -modfile="$m.mod" "$n" -count=1
 go test -modfile="$m.mod" -race "$n" -run 'TestDefaultSlicePool|TestUpload|TestSingleUpload' -count=1
 go test -modfile="$m.mod" "$n" -run 'TestDefaultSlicePool' -count=100
 go test -modfile="$m.mod" ./go/vt/mysqlctl/s3backupstorage -count=1
done
