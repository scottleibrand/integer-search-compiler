"""Run in an isolated interpreter only. No global changes persist."""

import hashlib
import sys
import time
from statistics import median
from pathlib import Path
from unittest.mock import patch

import illico
import numpy as np
import scanpy as sc
from adapter import candidate, rg, stock

path = Path(sys.argv[1])
if (
    hashlib.sha256(path.read_bytes()).hexdigest()
    != "0db367b991dd95809732b218539ede489bea99113807f62ebd7ccc970025fe38"
):
    raise ValueError("expected Scanpy PBMC3k processed example")
a = sc.read_h5ad(path)
a.raw.X.sort_indices()  # illico requires ordered indices, apply to everyone
b = a.raw.to_adata()
c = b.copy()
c.X = c.X.tocsc()
print(
    "rows, columns, stored, levels, groups",
    *b.shape,
    b.X.nnz,
    len(np.unique(b.X.data)),
    len(a.obs.louvain.cat.categories),
)


def scan(method, correct):
    with patch.object(rg._RankGenes, "wilcoxon", method):
        sc.tl.rank_genes_groups(a, "louvain", method="wilcoxon", tie_correct=correct)
    return a.uns["rank_genes_groups"]


def other(matrix, correct, batch):
    return illico.asymptotic_wilcoxon(
        matrix,
        True,
        "louvain",
        n_threads=4,
        use_continuity=False,
        exp_post_agg=True,
        tie_correct=correct,
        return_as_scanpy=True,
        batch_size=batch,
        n_genes=b.n_vars,
        precompile=False,
        use_rust=True,
    )


def compare(ref, r):
    return [
        key
        for key in ("names", "scores", "pvals", "pvals_adj", "logfoldchanges")
        if not all(
            np.array_equal(r[key][g], ref[key][g], equal_nan=key != "names")
            for g in ref[key].dtype.names
        )
    ]


def timed(fn):
    t = time.perf_counter()
    res = fn()
    return round((time.perf_counter() - t) * 1000, 2), res


for correct in (True, False):
    print("tie_correct", correct, flush=True)
    methods = {
        "scanpy": lambda: scan(stock, correct),
        "sdk": lambda: scan(candidate, correct),
    }
    for matrix in (b, c):
        for batch in ("~256", 2048):
            methods[f"illico-{matrix.X.format}-{batch}"] = lambda m=matrix, d=batch: (
                other(m, correct, d)
            )
    times = {k: [] for k in methods}
    for rep in range(4):
        for name in list(methods) if rep % 2 == 0 else list(methods)[::-1]:
            ms, r = timed(methods[name])
            if name == "scanpy":
                ref = r
            diffs = compare(ref, r)
            if name == "sdk" and diffs:
                raise AssertionError(diffs)
            if not rep:
                print("first_ms", name, ms, "different_fields", diffs, flush=True)
            else:
                times[name].append(ms)
    for k, v in times.items():
        print("median_ms", k, median(v), v, flush=True)

# Compare the same named rows, avoiding unsupported claims about numerical significance.
for ties in [True, False]:
    ref = scan(stock, ties)
    r = other(b, ties, 2048)
    for k in ["pvals", "pvals_adj", "logfoldchanges"]:

        def column(x):
            return np.concatenate([x[k][g].astype(float) for g in ref[k].dtype.names])

        assert all(
            np.array_equal(ref["names"][g], r["names"][g])
            for g in ref["names"].dtype.names
        )
        x, y = column(ref), column(r)
        print(
            "audit",
            ties,
            k,
            "max_abs",
            np.nanmax(abs(x - y)),
            "nonfinite_mismatch",
            np.sum(np.isfinite(x) != np.isfinite(y)),
        )
        if k == "pvals_adj":
            print("threshold_crossings_0.05", np.sum((x < 0.05) != (y < 0.05)))
