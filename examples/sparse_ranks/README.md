# Grouped sparse ranks in Scanpy

Experimental adaptation by OpenAI Codex. Scanpy's [rank_genes_groups](https://scanpy.readthedocs.io/en/stable/generated/scanpy.tl.rank_genes_groups.html) implements a widely used Wilcoxon workflow, e.g. [Galaxy's PBMC tutorial](https://training.galaxyproject.org/training-material/topics/single-cell/tutorials/scrna-scanpy-pbmc3k/tutorial.html). Scanpy has already parallelized ranking ([discussion](https://github.com/scverse/scanpy/issues/2060)). The specialized [illico](https://pypi.org/project/illico/) package is a strong alternative.

This is the SDK's grouped-counting idea applied to rank sums. Assign zero to every group member initially. Move every stored nonzero to its actual value, retaining counts per group. Sort only distinct levels. A tie of size t after p observations contributes 2p+t+1 doubled rank units per member, and t³−t to the tie correction. No dense rank matrix or quantization. Fallback to Scanpy on unsupported cases. The benchmark adapter temporarily replaces a private method for one call within an isolated process. Do not monkeypatch a running service.

Use Python 3.12 with scanpy 1.12.6, illico 0.7.1, scipy 1.18.1, numpy 2.5.5, numba 0.68.1, pandas 3.1.2 and anndata 0.13.5. Download [Scanpy's processed example](https://exampledata.scverse.org/scanpy/pbmc3k.h5ad) as /tmp/pb.h5ad. No data redistributed. From the repo root:

```sh
export PYTHONPATH="$PWD" OMP_NUM_THREADS=4 NUMBA_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 RAYON_NUM_THREADS=4
cd examples/sparse_ranks
python tests.py
python bench.py /tmp/pb.h5ad
python control.py /tmp/pb.h5ad
```

The integration uses the supplied labels and raw matrix, all groups against the rest and all features. Index sorting for illico is common untimed setup. Timings measure a complete in-memory call, excluding loading and JIT warmup. Retain the full first timings for context. Local caches may already be populated. The illico CSC trials start from a preconverted matrix. Scanpy and the SDK both start from CSR. We check exact array values in five output fields. A mismatch does not establish a consequential numerical difference.
