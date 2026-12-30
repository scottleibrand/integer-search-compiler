"""Exact ranks against SciPy, including signs, ties, explicit zeros and guard misses."""

import numpy as np
from scipy import sparse, stats
from isc.sparse_ranks import grouped_ranks


def check(a, labels):
    masks = np.arange(labels.max() + 1)[:, None] == labels
    ranks = stats.rankdata(a, axis=0)
    expected = masks @ ranks
    coef = np.array([stats.tiecorrect(col) for col in ranks.T])
    for kind in (sparse.csc_matrix, sparse.csr_matrix):
        x = kind(a)
        sums, ties = grouped_ranks(x, masks)
        np.testing.assert_array_equal(sums, expected)
        np.testing.assert_array_equal(ties, coef)


rng = np.random.default_rng(42)
for i in range(100):
    n = int(rng.integers(3, 200))
    groups = int(rng.integers(2, min(n, 12)))
    a = rng.integers(-10, 10, (n, 20)).astype("f" if i % 2 else "d")
    a[rng.random(a.shape) < 0.8] = 0
    a[:, 0] = 0
    a[:, 1] = 1
    check(a, rng.permutation(np.arange(n) % groups))


def route(x):
    return grouped_ranks(x, np.arange(2)[:, None] == np.arange(x.shape[0]) % 2)


check(np.arange(256, dtype=float)[:, None], np.arange(256) % 2)
assert route(sparse.csr_matrix(np.arange(257, dtype=float)[:, None])) is None
assert route(sparse.csc_matrix([[np.nan], [0.0]])) is None
assert route(sparse.csc_matrix([[np.inf], [0.0]])) is None
assert route(sparse.csc_matrix(([1.0, 2.0], [0, 0], [0, 2]), shape=(2, 1))) is None
assert grouped_ranks(sparse.eye(2, format="csr"), np.ones((2, 2), bool)) is None
assert route(np.eye(3)) is None
np.testing.assert_array_equal(
    route(sparse.csc_matrix(([0.0, 2.0], [0, 1], [0, 2]), shape=(2, 1)))[0], [[1], [2]]
)
print("100 seeded matrices in two formats, level boundary and rejection checks passed")
