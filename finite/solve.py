"""Exact variable elimination, with optional range-checked NumPy reductions."""
from dataclasses import dataclass
from itertools import product
from math import prod
from .frontend import BudgetError, Factor


@dataclass(frozen=True)
class Answer:
    value: int | None
    count: int
    witness: tuple | None


def flat(axes, assignment, sizes):
    k = 0
    for i in axes:
        k = k*sizes[i] + assignment[i]
    return k


def schedule(sizes, scopes, budget):
    """Minimize immediate join size, updating only affected neighborhoods."""
    neighbors = [{i} for i in range(len(sizes))]
    for scope in scopes:
        for i in scope:
            neighbors[i].update(scope)

    def cost(i):
        return prod(sizes[j] for j in neighbors[i]), len(neighbors[i]), i

    costs = {i:cost(i) for i in range(len(sizes))}
    steps = []
    while costs:
        cells, _, i = min(costs.values())
        if budget is not None:
            if cells > budget:
                raise BudgetError(f'join of {cells} cells exceeds budget')
            budget -= cells
        del costs[i]
        axes = neighbors[i]
        steps.append((i, tuple(sorted(axes)), cells))
        # Every table mentioning i is replaced by one on its other neighbors.
        for j in axes-{i}:
            neighbors[j].update(axes)
            neighbors[j].remove(i)
            costs[j] = cost(j)
    return steps


def reduce_python(sizes, group, i, axes, maximize):
    rest = tuple(j for j in axes if j != i)
    best, count, pick = [], [], []
    for context in product(*(range(sizes[j]) for j in rest)):
        digits = dict(zip(rest, context))
        val, ways, choice = None, 0, 0
        for d in range(sizes[i]):
            digits[i] = d
            v, w = 0, 1
            for scope, scores, counts in group:
                k = flat(scope, digits, sizes)
                w *= counts[k]
                if not w:
                    break
                v += scores[k]
            if not w:
                continue
            if val is None or (v > val if maximize else v < val):
                val, ways, choice = v, w, d
            elif val == v:
                ways += w
        best.append(val if ways else 0)
        count.append(ways)
        pick.append(choice)
    return best, count, pick


def reduce_numpy(np, sizes, group, i, axes, maximize):
    shape = tuple(sizes[j] for j in axes)
    values = np.zeros(shape, dtype=np.int64)
    counts = np.ones(shape, dtype=np.int64)
    for scope, scores, ways in group:
        sub = tuple(sizes[j] if j in scope else 1 for j in axes)
        values += np.asarray(scores, dtype=np.int64).reshape(sub)
        counts *= np.asarray(ways, dtype=np.int64).reshape(sub)
    values[counts == 0] = -(1 << 62) if maximize else (1 << 62)
    row = axes.index(i)
    pick = (np.argmax if maximize else np.argmin)(values, axis=row)
    best = (np.max if maximize else np.min)(values, axis=row, keepdims=True)
    ways = np.sum(counts, where=values == best, axis=row, dtype=np.int64)
    # Reset invalid costs before the next additions. Multiplicity carries validity.
    costs = np.where(ways == 0, 0, best.reshape(ways.shape))
    return costs.reshape(-1), ways.reshape(-1), pick.reshape(-1)


def quotient(sizes, factors):
    """Two coordinates can share a value representative if every slice agrees.

    Refine one partition per axis. Comparing tuples tests actual equality even
    if their hashes collide. A simultaneous replacement is then valid by
    changing one axis at a time. Preserve multiplicities for the counting pass.
    """
    incident = [[] for _ in sizes]
    for f in factors:
        for i in f.axes:
            incident[i].append(f)
    reps, weights = [], []
    for i, size in enumerate(sizes):
        labels = [0] * size
        for f in incident[i]:
            stride = prod(sizes[j] for j in f.axes if j > i)
            width = size * stride
            classes = {}
            for d in range(size):
                # The d-th slice, with all other coordinates in product order.
                values = tuple(f.values[start+offset] for start in
                               range(d*stride, len(f.values), width) for offset in range(stride))
                labels[d] = classes.setdefault((labels[d], values), len(classes))
            if len(classes) == size:
                break
        keep, counts = [], []
        for d, label in enumerate(labels):
            if label == len(keep):
                keep.append(d)
                counts.append(0)
            counts[label] += 1
        reps.append(keep)
        weights.append(counts)

    def shrink(f):
        if all(len(reps[i]) == sizes[i] for i in f.axes):
            return f
        values = tuple(f.values[flat(f.axes, dict(zip(f.axes, digits)), sizes)]
                       for digits in product(*(reps[i] for i in f.axes)))
        return Factor(f.axes, values, f.representation)

    return reps, weights, tuple(shrink(f) for f in factors)


def eliminate(domains, scores, gates, maximum, budget, backend, merge):
    original = tuple(map(len, domains))
    if merge:
        reps, weights, factors = quotient(original, scores + gates)
    else:
        reps, weights, factors = list(map(range, original)), (), scores + gates
    scores, gates = factors[:len(scores)], factors[len(scores):]
    sizes = tuple(map(len, reps))
    tables = [(f.axes, f.values, (1,)*len(f.values)) for f in scores]
    tables.extend((f.axes, (0,)*len(f.values), tuple(int(bool(x)) for x in f.values)) for f in gates)
    for i, counts in enumerate(weights):
        if sizes[i] < original[i]:
            tables.append(((i,), (0,)*sizes[i], counts))
    steps = schedule(sizes, [x[0] for x in tables], budget)
    # Each intermediate count describes choices of a disjoint set of eliminated
    # axes. Their product, and the sum over the current axis, fit under this bound.
    fits = (prod(original) < 1 << 63 and
            sum(max(map(abs, f.values)) for f in scores) < 1 << 62)
    np = None
    peak = max((s[2] for s in steps), default=1)
    if backend == 'numpy' and not fits:
        raise OverflowError('counts or costs require arbitrary precision')
    if backend == 'numpy' or (backend == 'auto' and fits and peak >= 4096):
        try:
            import numpy as np
        except ImportError:
            if backend == 'numpy':
                raise
    choices = []
    for i, axes, _ in steps:
        group = [f for f in tables if i in f[0]]
        tables = [f for f in tables if i not in f[0]]
        rest = tuple(j for j in axes if j != i)
        if np is None:
            values, ways, pick = reduce_python(sizes, group, i, axes, maximum)
        else:
            values, ways, pick = reduce_numpy(np, sizes, group, i, axes, maximum)
        tables.append((rest, values, ways))
        choices.append((i, rest, pick))
    val = sum(int(f[1][0]) for f in tables)
    count = prod(int(f[2][0]) for f in tables)
    witness = None
    if count:
        digits = {}
        for i, rest, pick in reversed(choices):
            digits[i] = int(pick[flat(rest, digits, sizes)])
        witness = tuple(d[reps[i][digits[i]]] for i,d in enumerate(domains))
    stats = dict(method='numpy-int64' if np is not None else 'python-int',
                 distinct_candidates=prod(sizes), order=[i for i,_,_ in steps], peak_cells=peak,
                 joined_cells=sum(s[2] for s in steps))
    return Answer(val if count else None, count, witness), stats
