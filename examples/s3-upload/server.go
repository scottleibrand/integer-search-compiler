// Local TLS receiver for synthetic S3 requests. Run from a fresh temporary directory.
package main

import (
	"context"
	"crypto/sha256"
	"encoding/pem"
	"encoding/xml"
	"fmt"
	"golang.org/x/time/rate"
	"io"
	"log"
	"net/http"
	"net/http/httptest"
	"net/http/httputil"
	"os"
	"path"
	"strconv"
	"strings"
	"sync"
	"time"
)

func must(err error) {
	if err != nil {
		log.Fatal(err)
	}
}
func main() {
	mbps, err := strconv.Atoi(os.Args[1])
	must(err)
	ms, err := strconv.Atoi(os.Args[2])
	must(err)
	limiter := rate.NewLimiter(rate.Limit(mbps*125000), 256<<10)
	var mu sync.Mutex
	inuse := map[string]int{}
	ids := map[string]map[int]string{}
	var total, peak, requests int
	ts := httptest.NewTLSServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		q := r.URL.Query()
		k := path.Base(r.URL.Path)
		if !strings.HasPrefix(k, "stripe-") {
			http.Error(w, "key", 400)
			return
		}
		if r.Method == "POST" && q.Has("uploads") {
			mu.Lock()
			ids[k] = map[int]string{}
			mu.Unlock()
			time.Sleep(time.Duration(ms) * time.Millisecond)
			fmt.Fprintf(w, "<InitiateMultipartUploadResult><Bucket>test-bucket</Bucket><Key>%s</Key><UploadId>%s</UploadId></InitiateMultipartUploadResult>", k, k)
			return
		}
		if r.Method == "PUT" && q.Get("uploadId") == k {
			pn, err := strconv.Atoi(q.Get("partNumber"))
			must(err)
			mu.Lock()
			total++
			inuse[k]++
			requests++
			peak = max(peak, inuse[k])
			mu.Unlock()
			var rd io.Reader = r.Body
			if strings.Contains(r.Header.Get("Content-Encoding"), "aws-chunked") {
				rd = httputil.NewChunkedReader(rd)
			}
			h := sha256.New()
			buf := make([]byte, 64<<10)
			size := 0
			for {
				n, e := io.ReadFull(rd, buf)
				if n > 0 {
					must(limiter.WaitN(context.Background(), n))
					h.Write(buf[:n])
					size += n
				}
				if e == io.EOF || e == io.ErrUnexpectedEOF {
					break
				}
				must(e)
			}
			io.Copy(io.Discard, r.Body)
			time.Sleep(time.Duration(ms) * time.Millisecond)
			tag := fmt.Sprintf("%x", h.Sum(nil))
			mu.Lock()
			ids[k][pn] = tag
			inuse[k]--
			total--
			mu.Unlock()
			w.Header().Set("ETag", tag)
			w.WriteHeader(200)
			return
		}
		if r.Method == "POST" && q.Get("uploadId") == k {
			var complete struct {
				Parts []struct {
					PartNumber int
					ETag       string
				} `xml:"Part"`
			}
			must(xml.NewDecoder(r.Body).Decode(&complete))
			mu.Lock()
			if len(complete.Parts) == 0 || len(complete.Parts) != len(ids[k]) {
				log.Fatal("missing parts")
			}
			var list strings.Builder
			for j, p := range complete.Parts {
				if p.PartNumber != j+1 || ids[k][j+1] != p.ETag || p.ETag == "" {
					log.Fatal("wrong part")
				}
				fmt.Fprintln(&list, p.ETag)
			}
			must(os.WriteFile(k, []byte(list.String()), 0600))
			must(os.WriteFile("counts", []byte(fmt.Sprint(peak, " ", requests)), 0600))
			mu.Unlock()
			time.Sleep(time.Duration(ms) * time.Millisecond)
			fmt.Fprint(w, "<CompleteMultipartUploadResult><ETag>ok</ETag></CompleteMultipartUploadResult>")
			return
		}
		log.Print("unexpected request: ", r.Method, r.URL)
		http.Error(w, "unsupported", 400)
	}))
	defer ts.Close()
	must(os.WriteFile("cert.pem", pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: ts.Certificate().Raw}), 0600))
	must(os.WriteFile("endpoint", []byte(ts.URL), 0600))
	io.Copy(io.Discard, os.Stdin)
}
