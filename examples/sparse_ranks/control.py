from pathlib import Path
from time import perf_counter
from statistics import median
import numpy as np
import scanpy as sc
import sys
from sorting import sort_kernel
from isc.sparse_ranks import _hist
from unittest.mock import patch
from adapter import rg,candidate

a=sc.read_h5ad(Path(sys.argv[1]))
a.raw.X.sort_indices()
x=a.raw.X.tocsc()
assert x.has_canonical_format and (x.data>0).all()
groups=a.obs.louvain.cat.codes.to_numpy(dtype=np.int64)
args=x.indptr,x.indices,x.data,groups,np.bincount(groups)
assert all(np.array_equal(a,b) for a,b in zip(_hist(*args),sort_kernel(*args)))
def bench(f):
    times=[]
    for _ in range(8):
        t=perf_counter()
        f()
        times.append(1000*(perf_counter()-t))
    return round(median(times[1:]),3)
for f in (sort_kernel,_hist):
    print(f.__name__,"kernel_ms",bench(lambda:f(*args)))
    with patch.object(rg._RankGenes,"wilcoxon",candidate),patch("isc.sparse_ranks._hist",f):
        print(f.__name__,"full_ms",bench(lambda:sc.tl.rank_genes_groups(a,"louvain",method="wilcoxon",tie_correct=True)))
