"""Experiment with Scanpy 1.12.6. Call only in a single-process benchmark."""

import numpy as np
from scipy import stats
from isc.sparse_ranks import grouped_ranks
import scanpy.tools._rank_genes_groups as rg

stock = rg._RankGenes.wilcoxon


def candidate(self, *, tie_correct):
    masks = self.groups_masks_obs
    result = grouped_ranks(self.X, masks) if self.ireference is None else None
    if result is None:
        yield from stock(self, tie_correct=tie_correct)
        return
    self._basic_stats()
    sums, coef = result
    n = self.X.shape[0]
    for i, m in enumerate(masks):
        k = np.count_nonzero(m)
        sd = np.sqrt((coef if tie_correct else 1) * k * (n - k) * (n + 1) / 12.0)
        with np.errstate(invalid="ignore"):
            z = (sums[i] - k * ((n + 1) / 2.0)) / sd
        z[np.isnan(z)] = 0
        yield i, z, 2 * stats.distributions.norm.sf(np.abs(z))
