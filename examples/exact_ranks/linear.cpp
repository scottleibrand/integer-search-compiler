// A fast direct control. No calls to the compiler and no floating point.
// The driver bounds binom(m+n,m) to leave a spare bit for addition.
#include <algorithm>
#include <cstdint>
#include <vector>
using wide = unsigned __int128;
extern "C" void linear(int m, int n, int u, std::uint64_t *out) {
    std::vector<wide> a(u + 1, 1), b(u + 1);
    for (int j = 1; j <= m; ++j) {
        // b[k] - b[k-j] = a[k] - a[k-n-j] from the Gaussian product.
        int k = 0;
        for (; k < j && k <= u; ++k) b[k] = a[k];
        for (; k < n + j && k <= u; ++k) b[k] = a[k] + b[k-j];
        for (; k <= u; ++k) b[k] = a[k] + b[k-j] - a[k-n-j];
        a.swap(b);
    }
    out[0] = std::uint64_t(a[u]);
    out[1] = std::uint64_t(a[u] >> 64);
}
