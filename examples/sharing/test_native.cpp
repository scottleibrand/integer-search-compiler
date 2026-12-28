// Compare the native entry with a two-buffer recurrence under sanitizers.
#include "../../finite/word.cpp"
#include <cassert>
#include <iostream>

int main() {
    int tests = 0;
    for (int m = 3; m <= 12; ++m) for (int n = 12; n < 70; n += 2) {
        const int last = 2*n+2;
        std::vector<W> a(last+1, 1), b(a);
        for (int j = 1; j <= m; ++j) {
            for (int i = 0; i <= last; ++i)
                b[i] = a[i] + (i >= j ? b[i-j] : 0) - (i >= n+j ? a[i-n-j] : 0);
            a.swap(b);
        }
        for (int width : {n, last}) for (int k = 0; k <= last; ++k) {
            U v[5] = {U(n), U(k), 0, 0, 0}, ans[2];
            assert(!word_ranks(m, width, last, 1, v, ans));
            assert((W(ans[1]) << 64 | ans[0]) == a[k]);
            v[2] = 1;
            v[3] = U(a[k]);
            v[4] = U(a[k] >> 64);
            assert(!word_ranks(m, width, last, 1, v, ans));
            assert(ans[0] == U(k+1) && !ans[1]);
            tests += 2;
        }
    }
    // Check every retained entry, including padding before target zero.
    int weights[] = {3, 7, 7, 11, 13};
    constexpr int width = 41;
    std::vector<W> dp(8192, 0);
    dp[0] = 1;
    for (int w : weights)
        for (int i = w; i < 8192; ++i) dp[i] += dp[i-w];
    for (int n = 0; n < 8192; n += 11) {
        U values[2*width] = {};
        int bits = n < 4096 ? 64 : 128;
        assert(!word_weighted(n, 5, weights, width, bits, values));
        for (int j = 0; j < width; ++j) {
            int i = n-width+1+j;
            W got = W(values[j+width])<<64 | values[j];
            assert(got == (i<0 ? 0 : dp[i]));
            ++tests;
        }
    }
    std::cout << tests << " sanitizer comparisons passed\n";
}
