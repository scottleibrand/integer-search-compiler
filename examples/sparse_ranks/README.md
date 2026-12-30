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

## Verification and limits

Run `lean isc/SparseRanks.lean` from the root (Lean 4.35.0 or 4.37.0-rc2). [Seven checks](axioms.txt) cover the midrank identity, grouped vs expanded rank sums for any one group, implicit-zero bookkeeping, tie sizes, empty buckets and accumulator bounds. The starting point is correctly ordered tie blocks and group membership. Lean does not verify the sparse conversion, construction and ordering of those blocks, Numba implementation, floating-point statistics, external packages or the Python adapter. This extends the SDK's counting techniques. It is not a PastaLean translation of Scanpy.

Use well-formed SciPy input only. This implementation accepts finite native float32/64 CSR/CSC, up to 200,000 rows and 2–64 nonempty groups partitioning all rows. The 256-level limit includes a reserved zero slot. A new 256th distinct nonzero causes the entire computation to decline. This is for sparse repeated values. On high-cardinality input the scan for each level can be expensive before fallback. Normalize neither the input nor the values to force a match.

[Sorting control](sorting.txt) keeps the same Scanpy pipeline and changes only the kernel on this positive-stored-value matrix. It checks equality of all doubled sums and tie numerators, then alternates method order, with two warmups and 12 measured calls per method. The kernel median fell from 26.6 to 10.0 ms. End to end it fell from 274 to 207 ms. The difference of these differences is not attributable to the kernel alone. Times vary on shared hardware.

## Which comparison matters?

[Scanpy's example](https://scanpy.readthedocs.io/en/1.12.x/generated/scanpy.datasets.pbmc3k_processed.html) has 2,638 rows, 13,714 columns, 2,238,732 stored values and eight supplied groups. All 109,712 group-column results are retained. This tests a documented statistical operation on public data, not application telemetry.

For an apples-to-apples comparison with Scanpy 1.12.6, disable illico's continuity correction and set `exp_post_agg=True` to exponentiate after averaging. The [control run](default-aggregation.txt) instead used the illico default for exponentiation. That produced a maximum absolute log fold change discrepancy of 3.17. The two conventions answer different questions. Only the aligned configuration is used for the headline comparison. The SDK did not use illico in either run.

[Aligned warm medians](results.txt), milliseconds per in-memory call:

| Tie correction | Scanpy 1.12.6 | SDK | Fastest tested illico CSR | Fastest tested illico prebuilt CSC |
|---|---:|---:|---:|---:|
| On | 4111 | 274 | 138 | 131 |
| Off (default) | 2508 | 190 | 255 | 149 |

The SDK matched all five fields exactly here. For illico CSR with batches of 2,048, aligned log fold changes matched, adjusted p-values differed by at most 1.56e-15 and there were zero crossings of 0.05. This is no evidence of a practical decision advantage. Use the specialist if speed is the priority and those small differences are acceptable. There is no general fastest-method claim. Each median uses three warm trials and there was substantial variation across runs, including 778 ms for the SDK with tie correction in the earlier control. A first-use JIT compile can cost seconds. This example is evidence for grouping over sorting on the same pipeline, not a drop-in production deployment.
