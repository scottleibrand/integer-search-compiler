#include <stdint.h>
#include <stddef.h>
struct Pair {uint64_t lo, hi;};
extern "C" Pair isc_carry(const uint64_t*, size_t);
// Same count of descents as the single-tail loop in finite/word.cpp.
extern "C" __attribute__((noinline)) Pair portable(const uint64_t* p, size_t n) {
    uint64_t last=0, high=0;
    for (size_t i=0;i<n;++i) {
        high+=p[i]<last;
        last=p[i];
    }
    return {last,high};
}
extern "C" Pair repeat(const uint64_t* p, size_t n, int which) {
    auto f = which ? isc_carry : portable;
    Pair q{0,0};
    for (int i=0;i<128;++i) {
        Pair r=f(p,n);
        q.lo=r.lo;
        q.hi+=r.hi;
    }
    return q;
}
