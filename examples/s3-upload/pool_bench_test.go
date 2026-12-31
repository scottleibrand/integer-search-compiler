package transfermanager

import (
	"context"
	"fmt"
	"testing"
)

func BenchmarkPoolDemand(b *testing.B) {
	ctx := context.Background()
	const part = 5 << 20
	const capacity = 6
	for _, used := range []int{1, 2, 6} {
		b.Run(fmt.Sprintf("borrow%d", used), func(b *testing.B) {
			var buf [capacity][]byte
			b.ReportAllocs()
			for b.Loop() {
				p := newDefaultSlicePool(part, capacity)
				for i := range used {
					var err error
					buf[i], err = p.Get(ctx)
					if err != nil {
						b.Fatal(err)
					}
				}
				for i := range used {
					p.Put(buf[i])
					buf[i] = nil
				}
				p.Close()
			}
		})
	}
	b.Run("reused", func(b *testing.B) {
		p := newDefaultSlicePool(part, capacity)
		defer p.Close()
		buf, err := p.Get(ctx)
		if err != nil {
			b.Fatal(err)
		}
		p.Put(buf)
		b.ReportAllocs()
		for b.Loop() {
			buf, err := p.Get(ctx)
			if err != nil {
				b.Fatal(err)
			}
			p.Put(buf)
		}
	})
}
