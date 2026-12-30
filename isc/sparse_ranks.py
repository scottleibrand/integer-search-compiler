"""Optional Scanpy-independent grouped ranks. Reject unsupported inputs with None."""

import numpy as np
from numba import njit, prange
from scipy import sparse


@njit(cache=True, parallel=True)
def _hist(ptr, idx, vals, labels, sizes):
    n, k, p = len(labels), len(sizes), len(ptr) - 1
    sums = np.zeros((p, k), np.int64)
    ties = np.zeros(p, np.int64)
    for j in prange(p):
        # IDs in first-seen order. Index 0 holds all implicit and explicit zeros.
        levels = np.empty(256, np.float64)
        hist = np.empty((256, k), np.int64)
        levels[0] = 0.0
        hist[0, :] = sizes
        used = 1
        for a in range(ptr[j], ptr[j + 1]):
            value = vals[a]
            if value == 0:
                continue
            g = labels[idx[a]]
            u = 1
            while u < used and levels[u] != value:
                u += 1
            if u == used:
                if used == 256:
                    used = 0
                    break
                levels[u] = value
                hist[u, :] = 0
                used += 1
            hist[u, g] += 1
            hist[0, g] -= 1
        if not used:
            ties[j] = -1
            continue
        before = 0
        for u in np.argsort(levels[:used]):
            block = hist[u, :].sum()
            for g in range(k):
                sums[j, g] += hist[u, g] * (2 * before + block + 1)
            ties[j] += block**3 - block
            before += block
    return sums, ties


def grouped_ranks(x, masks):
    """Return group midrank sums and tie coefficients for a partition of rows."""
    if (
        not sparse.issparse(x)
        or x.format not in ("csr", "csc")
        or x.dtype not in (np.dtype("float32"), np.dtype("float64"))
        or not 2 <= x.shape[0] <= 200000
        or not x.shape[1]
        or not isinstance(masks, np.ndarray)
        or masks.dtype != np.bool_
        or masks.ndim != 2
        or masks.shape[1] != x.shape[0]
        or not 2 <= len(masks) <= 64
        or not masks.any(axis=1).all()
        or not np.all(masks.sum(axis=0) == 1)
        or not np.isfinite(x.data).all()
    ):
        return None
    a = x.tocsc()
    if not a.has_canonical_format:
        return None
    sums, ties = _hist(
        a.indptr, a.indices, a.data, masks.argmax(axis=0), masks.sum(axis=1)
    )
    if (ties < 0).any():
        return None
    n = x.shape[0]
    return sums.T * 0.5, 1.0 - ties / (n**3 - n)
