// Local benchmark harness. Copy into go/vt/mysqlctl/s3backupstorage during replay only.
package s3backupstorage

import (
	"bufio"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"fmt"
	"github.com/aws/aws-sdk-go-v2/aws"
	"github.com/aws/aws-sdk-go-v2/credentials"
	"github.com/aws/aws-sdk-go-v2/service/s3"
	"github.com/planetscale/pargzip"
	"github.com/stretchr/testify/require"
	"hash"
	"io"
	"net/http"
	"os"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
	"vitess.io/vitess/go/vt/logutil"
	stats "vitess.io/vitess/go/vt/mysqlctl/backupstats"
	"vitess.io/vitess/go/vt/mysqlctl/backupstorage"
)

const ps = 5 << 20

type digests struct {
	h    hash.Hash
	list strings.Builder
	n    int
}

func (d *digests) finish() { fmt.Fprintf(&d.list, "%x\n", d.h.Sum(nil)); d.h.Reset() }
func (d *digests) Write(p []byte) (int, error) {
	length := len(p)
	for len(p) > 0 {
		n := min(len(p), ps-d.n%ps)
		d.h.Write(p[:n])
		d.n += n
		p = p[n:]
		if d.n%ps == 0 {
			d.finish()
		}
	}
	return length, nil
}
func TestUploadLink(t *testing.T) {
	get := func(k string) int { n, e := strconv.Atoi(os.Getenv(k)); require.NoError(t, e); return n }
	read := func(name string) string { b, e := os.ReadFile(name); require.NoError(t, e); return string(b) }
	if os.Getenv("STRIPES") == "" {
		t.Skip()
	}
	n, c, rawMiB := get("STRIPES"), get("C"), get("MIB")
	zipped := get("ZIP") == 1
	if c != 0 {
		uploadConcurrency = c
	}
	bucket = "test-bucket"
	certs := x509.NewCertPool()
	require.True(t, certs.AppendCertsFromPEM([]byte(read("cert.pem"))))
	tr := &http.Transport{TLSClientConfig: &tls.Config{RootCAs: certs}, MaxIdleConnsPerHost: 128, MaxIdleConns: 128}
	defer tr.CloseIdleConnections()
	cl := s3.NewFromConfig(aws.Config{Region: "us-east-1", Credentials: credentials.NewStaticCredentialsProvider("local", "local", ""), HTTPClient: &http.Client{Transport: tr}}, func(o *s3.Options) {
		o.BaseEndpoint = aws.String(read("endpoint"))
		o.UsePathStyle = true
		o.RetryMaxAttempts = 1
	})
	bh := &S3BackupHandle{s3Client: cl, bs: &S3BackupStorage{params: backupstorage.Params{Logger: logutil.NewMemoryLogger(), Stats: stats.NoStats()}}}
	src, e := os.Open(os.Getenv("INPUT"))
	require.NoError(t, e)
	defer src.Close()
	buffers := make([]*bufio.Writer, n)
	files := make([]io.WriteCloser, n)
	ws := make([]io.Writer, n)
	hashes := make([]digests, n)
	var compressors []io.Closer
	runtime.GC()
	begin := time.Now()
	for i := range ws {
		files[i], e = bh.AddFile(t.Context(), fmt.Sprintf("stripe-%d", i), int64(rawMiB<<20)/int64(n))
		require.NoError(t, e)
		hashes[i].h = sha256.New()
		buffers[i] = bufio.NewWriterSize(io.MultiWriter(files[i], &hashes[i]), 2<<20)
		ws[i] = buffers[i]
		if zipped {
			z := pargzip.NewWriter(ws[i])
			z.ChunkSize = 250000
			z.Parallel = 2
			z.CompressionLevel = 1
			ws[i] = z
			compressors = append(compressors, z)
		}
	}
	buf := make([]byte, 102400)
	left := rawMiB << 20
	for j := 0; left > 0; j++ {
		b := buf[:min(left, len(buf))]
		nr, err := io.ReadFull(src, b)
		if err == io.EOF || err == io.ErrUnexpectedEOF {
			_, err = src.Seek(0, 0)
			require.NoError(t, err)
			_, err = io.ReadFull(src, b[nr:])
		}
		require.NoError(t, err)
		_, err = ws[j%n].Write(b)
		require.NoError(t, err)
		left -= len(b)
	}
	for _, z := range compressors {
		require.NoError(t, z.Close())
	}
	for i, f := range files {
		require.NoError(t, buffers[i].Flush())
		require.NoError(t, f.Close())
	}
	bh.Wait()
	require.NoError(t, bh.Error())
	elapsed := time.Since(begin)
	var ru syscall.Rusage
	require.NoError(t, syscall.Getrusage(syscall.RUSAGE_SELF, &ru))
	var bytes int
	for i := range hashes {
		h := &hashes[i]
		if h.n%ps != 0 {
			h.finish()
		}
		bytes += h.n
		require.Equal(t, h.list.String(), read(fmt.Sprintf("stripe-%d", i)))
	}
	var peak, requests int
	_, e = fmt.Sscan(read("counts"), &peak, &requests)
	require.NoError(t, e)
	require.LessOrEqual(t, peak, uploadConcurrency)
	fmt.Printf("RESULT,%d,%d,%t,%d,%d,%d,%d,%d,%d\n", n, uploadConcurrency, zipped, rawMiB, bytes, peak, requests, ru.Maxrss*1024, elapsed.Microseconds())
}
