#include "isc_selection.h"
#include <algorithm>
#include <array>
#include <limits>
#include <numeric>
#include <tuple>

namespace {
constexpr int N = 128, K = 32;
using Slate = std::array<int32_t,K>;

auto key(isc_value v) {
    return std::make_tuple(v.protected_count, -v.repeats, -v.shortfall, v.utility);
}

// No allocation in recursion. One ordered search owns all state.
struct Search {
    const isc_row *rows;
    const int32_t *weights, *quotas, *exclude;
    int n, k, flags;
    uint64_t budget;
    isc_stop stop;
    void *context;
    isc_result out{};
    Slate path{}, best{};
    bool used[N]{}, linked[N]{};
    int order[N]{}, predecessor[N]{};
    int64_t cost[N][N]{};

    bool valid(int i) const { return i >= 0 && i < n; }

    bool append(int d, int i, int count, isc_value &v) const {
        if (!valid(i) || used[i]) return false;
        const auto &r = rows[i];
        if (d && r.group >= 0 && rows[path[d-1]].group == r.group) {
            if (flags & ISC_NO_REPEAT) return false;
            ++v.repeats;
        }
        int missing = std::max(0, quotas[d] - count - r.preferred);
        if (missing && (flags & ISC_REQUIRE_QUOTAS)) return false;
        v.shortfall += missing;
        v.protected_count += r.protected_item;
        v.utility += weights[d] * r.score;
        if (linked[i]) for (int j = 0; j < d; ++j) {
            int64_t c = cost[i][path[j]];
            if (c < 0) return false;
            v.utility -= c;
        }
        return true;
    }

    void offer(isc_value v) {
        if (exclude && std::equal(path.begin(), path.begin()+k, exclude)) return;
        if (!out.found || key(v) > key(out.value) ||
            (key(v) == key(out.value) && path < best)) {
            best = path;
            out.value = v;
            out.found = 1;
        }
    }

    // Ignore conflicts, penalties and publisher constraints. Sorted nonnegative
    // weights make the largest remaining scores an upper bound even below zero.
    isc_value optimistic(int d, int count, isc_value v) const {
        int j = d, available = 0, preferred = 0;
        for (int a = 0; a < n; ++a) {
            int i = order[a];
            if (used[i]) continue;
            available += rows[i].protected_item;
            preferred += rows[i].preferred;
            if (j < k) v.utility += weights[j++] * rows[i].score;
        }
        v.protected_count += std::min(k-d, available);
        for (j = d; j < k; ++j)
            v.shortfall += std::max(0, quotas[j] - count - std::min(preferred, j-d+1));
        return v;
    }

    void visit(int d, int count, isc_value v) {
        if (out.nodes >= budget || (stop && !(out.nodes % 64) && stop(context))) {
            out.complete = 0;
            return;
        }
        ++out.nodes;
        if (d == k) { offer(v); return; }
        const auto limit = optimistic(d, count, v);
        if ((flags & ISC_REQUIRE_QUOTAS) && limit.shortfall) return;
        if (out.found && (key(limit) < key(out.value) ||
            (key(limit) == key(out.value) &&
             std::lexicographical_compare(best.begin(), best.begin()+d, path.begin(), path.begin()+d)))) return;
        for (int a = 0; a < n && out.complete; ++a) {
            int i = order[a];
            if (used[i] || (predecessor[i] >= 0 && !used[predecessor[i]])) continue;
            isc_value next = v;
            if (!append(d,i,count,next)) continue;
            path[d] = i;
            used[i] = true;
            visit(d+1,count+rows[i].preferred,next);
            used[i] = false;
        }
    }

    // Try a caller-supplied incumbent and a deadline-aware greedy construction.
    void seed(int d, int count, isc_value v, const int32_t *warm) {
        int start = d;
        for (; d < k; ++d) {
            int choice = -1;
            isc_value chosen{};
            for (int a = 0; a < (warm ? 1 : n); ++a) {
                int i = warm ? warm[d] : order[a];
                isc_value next = v;
                if (append(d,i,count,next) && (choice < 0 || key(next) > key(chosen))) {
                    choice = i;
                    chosen = next;
                }
            }
            if (choice < 0) break;
            path[d] = choice;
            used[choice] = true;
            count += rows[choice].preferred;
            v = chosen;
        }
        if (d == k) offer(v);
        while (d > start) used[path[--d]] = false;
    }
};
}

extern "C" int32_t isc_select_v1(const isc_row *rows, int32_t n, const int32_t *weights,
    const int32_t *quotas, int32_t k, int32_t flags, const isc_edge *edges, int32_t m,
    const int32_t *pinned, int32_t p, const int32_t *warm, const int32_t *exclude,
    uint64_t nodes, isc_stop stop, void *context, int32_t *output, isc_result *result) {
    if (!result || !rows || !weights || !quotas || !output || n < 1 || n > N ||
        k < 1 || k > n || k > K || p < 0 || p > k || (p && !pinned) || m < 0 ||
        m > n*(n-1)/2 || (m && !edges) || !nodes || (flags & ~3)) return -1;
    Search s{rows,weights,quotas,exclude,n,k,flags,nodes,stop,context};
    int64_t sum = 0;
    for (int i = 0; i < k; ++i) {
        if (weights[i] < 0 || (i && weights[i] > weights[i-1]) ||
            quotas[i] < 0 || quotas[i] > i+1) return -1;
        sum += weights[i];
    }
    __int128 magnitude = 0;
    for (int i = 0; i < n; ++i) {
        if (rows[i].group < -1 || (rows[i].preferred & ~1) || (rows[i].protected_item & ~1)) return -1;
        __int128 x = rows[i].score;
        magnitude = std::max(magnitude, x < 0 ? -x : x);
    }
    magnitude *= sum;
    for (int e = 0; e < m; ++e) {
        auto [i,j,c] = edges[e];
        if (!s.valid(i) || !s.valid(j) || i == j || c < -1 || c == 0 || s.cost[i][j]) return -1;
        s.cost[i][j] = s.cost[j][i] = c;
        s.linked[i] = s.linked[j] = true;
        if (c > 0) magnitude += c;
    }
    if (magnitude > std::numeric_limits<int64_t>::max()) return -2;
    s.out.complete = 1;
    int count = 0;
    isc_value v{};
    for (int d = 0; d < p; ++d) {
        int i = pinned[d];
        if (!s.valid(i) || s.used[i]) return -1;
        if (!s.append(d,i,count,v)) { *result = s.out; return 0; }
        s.used[i] = true;
        s.path[d] = i;
        count += rows[i].preferred;
    }
    std::iota(s.order,s.order+n,0);
    std::sort(s.order,s.order+n,[&](int i,int j) {
        return rows[i].score != rows[j].score ? rows[i].score > rows[j].score : i < j;
    });
    std::fill(s.predecessor,s.predecessor+n,-1);
    // Exchangeable unlinked items can be drawn in descending value order.
    // With equal weights a lower-scored item could win an index tie, so
    // only group if exchange also preserves the canonical witness.
    if (!exclude) for (int a = 0; a < n; ++a) {
        int i = s.order[a];
        if (s.linked[i] || s.used[i]) continue;
        for (int b = a-1; b >= 0; --b) {
            int j = s.order[b];
            if (j < i && !s.linked[j] && !s.used[j] && rows[i].group == rows[j].group &&
                rows[i].preferred == rows[j].preferred && rows[i].protected_item == rows[j].protected_item) {
                s.predecessor[i] = j;
                break;
            }
        }
    }
    s.out.bound = s.optimistic(p,count,v);
    if (warm && (!p || std::equal(pinned,pinned+p,warm))) s.seed(p,count,v,warm);
    s.seed(p,count,v,nullptr);
    s.visit(p,count,v);
    if (s.out.found) {
        std::copy_n(s.best.begin(),k,output);
        if (s.out.complete) s.out.bound = s.out.value;
    }
    *result = s.out;
    return 0;
}
