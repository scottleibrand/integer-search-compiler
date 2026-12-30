"""Control for the PBMC benchmark only, which has strictly positive stored values."""

import numpy as np
from numba import njit, prange


@njit(cache=True, parallel=True)
def sort_kernel(ptr, idx, vals, labels, sizes):
    n, k, p = len(labels), len(sizes), len(ptr) - 1
    sums = np.zeros((p, k), np.int64)
    ties = np.zeros(p, np.int64)
    for j in prange(p):
        lo = ptr[j]
        v = vals[lo : ptr[j + 1]]
        order = np.argsort(v)
        zero = n - len(v)
        sums[j, :] = sizes * (zero + 1)
        ties[j] = zero**3 - zero
        i = 0
        while i < len(v):
            end = i + 1
            while end < len(v) and v[order[end]] == v[order[i]]:
                end += 1
            count = end - i
            ties[j] += count**3 - count
            for t in range(i, end):
                g = labels[idx[lo + order[t]]]
                sums[j, g] += zero + i + end
            i = end
    return sums, ties
