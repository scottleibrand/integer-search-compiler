// Independent low-to-high digit extraction. The weights and all targets
// share a single call. Every intermediate mass is below 2^(d*bits+1).
#include <algorithm>
#include <bit>
#include <cstdint>
#include <vector>
using U = std::uint64_t;
using W = unsigned __int128;

extern "C" int digits(const int* weights, int d, const U* queries, int size, U* answers) {
    int degree = 0;
    for (int i = 0; i < d; ++i) {
        if (weights[i] <= 0 || weights[i] > 1000000-degree) return 1;
        degree += weights[i];
    }
    if (!degree) return 1;
    std::vector<W> p(2*degree+1);
    for (int i = 0; i < size; ++i) {
        U n = queries[i];
        if (d*std::bit_width(n) >= 128) return 1;
        p[0] = 1;
        int top = 0;
        while (n) {
            // Numerator times the binary choices, truncated at the wanted index.
            for (int j = 0; j < d; ++j) {
                int w = weights[j];
                int high = int(std::min<U>(n,top+w));
                std::fill(p.begin()+top+1,p.begin()+high+1,W(0));
                for (int t = high; t >= w; --t) p[t] += p[t-w];
                top = high;
            }
            if (top < int(n&1)) { p[0] = 0; break; }
            top = (top-int(n&1))/2;
            for (int j = 0; j <= top; ++j) p[j] = p[2*j+(n&1)];
            n >>= 1;
        }
        answers[2*i] = U(p[0]);
        answers[2*i+1] = U(p[0]>>64);
    }
    return 0;
}
