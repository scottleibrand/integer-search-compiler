// Signed ranks. Row k convolves row k-1 with (1+z^k)/2.
// Store the left half between steps. Materialize only the requested rows.
#include <algorithm>
#include <vector>
#include <new>
extern "C" __attribute__((visibility("default"))) int
signed_ranks(int n, double *out, int half, double **targets) {
    if (n<0 || n>1000 || !out) return 1;
    try {
        const int degree=n*(n+1)/2;
        std::vector<double> scratch((half ? degree/2 : degree)+1);
        double *p=n%2 ? scratch.data() : out;
        double *q=n%2 ? out : scratch.data();
        p[0]=1;
        if (targets && targets[0]) targets[0][0]=1;
        for (int k=1, d=0; k<=n; d+=k,++k) {
            if (!half) {
                for (int i=0; i<k; ++i) q[i]=p[i]*0.5;
                for (int i=k; i<=d; ++i) q[i]=p[i]*0.5+p[i-k]*0.5;
                for (int i=d+1; i<=d+k; ++i) q[i]=p[i-k]*0.5;
            } else {
                int i=0, last=(d+k)/2;
                for (; i<k && i<=last; ++i) q[i]=p[std::min(i,d-i)]*0.5;
                for (; i<=d/2; ++i) q[i]=p[i]*0.5+p[i-k]*0.5;
                for (; i<=last; ++i) q[i]=p[d-i]*0.5+p[i-k]*0.5;
            }
            std::swap(p,q);
            double *dest = k==n ? out : (targets ? targets[k] : nullptr);
            if (dest) {
                if (dest!=p) std::copy_n(p, (half ? (d+k)/2 : d+k)+1, dest);
                if (half)
                    for (int i=0; i<(d+k+1)/2; ++i) dest[d+k-i]=p[i];
            }
        }
        return 0;
    } catch (const std::bad_alloc&) { return 2; }
}
