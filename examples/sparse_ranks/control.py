from pathlib import Path
from time import perf_counter
from statistics import median
import numpy as np
import scanpy as sc
import sys
from sorting import sort_kernel
from isc.sparse_ranks import _hist
from unittest.mock import patch
from adapter import rg, candidate

a = sc.read_h5ad(Path(sys.argv[1]))
a.raw.X.sort_indices()
x = a.raw.X.tocsc()
assert x.has_canonical_format and (x.data > 0).all()
groups = a.obs.louvain.cat.codes.to_numpy(dtype=np.int64)
args = x.indptr, x.indices, x.data, groups, np.bincount(groups)
assert all(np.array_equal(a, b) for a, b in zip(_hist(*args), sort_kernel(*args)))


def bench(fn):
    samples = {_hist: [], sort_kernel: []}
    for i in range(14):
        for f in list(samples) if i % 2 == 0 else list(samples)[::-1]:
            start = perf_counter()
            fn(f)
            if i >= 2:
                samples[f].append(round(1000 * (perf_counter() - start), 3))
    for f, t in samples.items():
        print(f.__name__, "median_ms", median(t), t)


def full(f):
    with (
        patch.object(rg._RankGenes, "wilcoxon", candidate),
        patch("isc.sparse_ranks._hist", f),
    ):
        sc.tl.rank_genes_groups(a, "louvain", method="wilcoxon", tie_correct=True)


print("Kernel only on CSC")
bench(lambda f: f(*args))
print("Full call on CSR")
bench(full)
