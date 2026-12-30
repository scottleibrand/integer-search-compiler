"""Lazy entry points for expert backends. None implies Python source equivalence."""
from importlib import import_module

# Name, callable, selection clue, guide. All paths relative to the checkout.
ROWS = [
    ('submultisets', 'isc.multisets.counts', 'discover shared bounded-sum factors, check polynomial proposals', 'examples/multisets/README.md'),
    ('joint_range', 'isc.joint.joint_range', 'which totals partial joint counts allow for rows with every property', 'examples/joint/README.md'),
    ('thresholds', 'isc.sweep.threshold_rows', 'all binary confusion counts by observed cutoff', 'examples/sweep/README.md'),
    ('threshold_grid', 'isc.sweep.grid_rows', 'all binary counts at arbitrary requested cutoffs', 'examples/grid/README.md'),
    ('maximin', 'isc.sweep.maximin_threshold', 'maximize the weaker of recall and specificity', 'examples/sweep/README.md'),
    ('views', 'views.Program', 'residues, capped prime exponents, projected integer expressions', 'README.md'),
    ('specialize', 'views.specialize', 'select and cache projections from samples', 'README.md'),
    ('products', 'products.ProductProgram', 'exact rational signs, powers and monotone cutoffs', 'PRODUCTS.md'),
    ('paths', 'parametric.partition', 'partition an interval by affine decisions', 'PATHS.md'),
    ('budgets', 'equal_shares.EqualShares', 'approval budgets and grouped balances', 'PATHS.md'),
    ('finite', 'finite.compile_search', 'factor elimination, grouping, masks, counts, min/max, ties', 'finite/README.md'),
    ('ranges', 'finite.Search.range_counts', 'range histograms, packed suffixes, sweep joins, sparse tails', 'finite/RANGES.md'),
    ('sums', 'finite.compile_sum', 'independent, weakly ordered or strict progressions, native word recovery', 'finite/SUMS.md'),
    ('rank', 'finite.count_box_le', 'one rank cutoff, truncated recurrence, native arithmetic', 'finite/SUMS.md'),
    ('rank_batch', 'finite.rank_batch', 'share rank prefixes across sample sizes and scores', 'finite/SUMS.md'),
    ('certified_ranks', 'isc.rank_exact.source', 'emit checked Lean for periodic counts, cutoff batches and shift intervals', 'examples/shift/README.md'),
    ('weighted', 'finite.weighted_counts', 'exact weighted vector counts at large targets', 'finite/WEIGHTED.md'),
    ('batch', 'finite.compile_batch', 'fuse related goals and shared layouts', 'finite/BATCH.md'),
    ('native', 'finite.Search.native', 'dense or sparse C++, Metal, caching and incremental scores', 'finite/INCREMENTAL.md'),
    ('cnf', 'finite.cnf.count', 'Boolean clauses and independent components', 'finite/CNF.md'),
    ('boolean', 'finite.guarded.prepare', 'guarded Boolean equivalence and small answer replay', 'finite/CNF.md'),
    ('union', 'finite.coverage.union_counts', 'weighted coverage masks, symmetry and witnesses', 'finite/README.md'),
    ('pairs', 'finite.coverage.union_histogram', 'connected corrections, states or native pairs', 'finite/PAIRS.md'),
    ('words', 'finite.word.compile_union', 'word bounds, direct native connected histograms', 'finite/PAIRS.md'),
    ('scan', 'loops.lowering.parse', 'divisibility, periods, residue tables, vector scans and variable windows', 'loops/README.md'),
    ('map', 'kernels.compiler.emit_source', 'bounded integer maps, segmented recurrences and Metal kernels', 'kernels/README.md'),
    ('bounds', 'kernels.bounds.certify', 'prove recurrence families fit machine words and determine dependencies', 'kernels/FAMILIES.md'),
    ('grid', 'kernels.compiler.Grid', 'shape for the recurrence compiler', 'kernels/FAMILIES.md'),
    ('frontier', 'kernels.path_frontier.emit_frontier', 'DAG resource/reward frontiers', 'kernels/FRONTIER.md'),
    ('verify', 'check_lean.verify', 'replay plan certificates under their documented assumptions', 'VERIFICATION.md'),
]


def technique(name):
    entry = {k:v for k,v,_,_ in ROWS}[name]
    parts = entry.split('.')
    while True:
        try:
            module = import_module('.'.join(parts))
            break
        except ModuleNotFoundError as error:
            if len(parts) == 1 or not '.'.join(parts).startswith(error.name):
                raise
            parts.pop()
    for field in entry.split('.')[len(parts):]:
        module = getattr(module,field)
    return module

COMMANDS = [
    ('emit.py', 'emit C++ or Metal, validate bounded plans and period certificates', 'VERIFICATION.md'),
    ('loops/batch.py', 'batch CPU, OpenCL and experimental CUDA/HIP divisibility scans', 'loops/BATCH.md'),
    ('loops/bench.py', 'vector progression schedules and complete route audit', 'loops/CPU.md'),
    ('kernels/run.py', 'map and recurrence workloads, CPU threads and optional Metal', 'kernels/README.md'),
    ('kernels/stream.py', 'adaptive stream execution, reuse unchanged rows after edits', 'kernels/STREAMS.md'),
]
