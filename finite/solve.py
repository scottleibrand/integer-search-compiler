"""Exact variable elimination, with optional range-checked NumPy reductions."""
from dataclasses import dataclass
from itertools import product
from math import prod
from .frontend import BudgetError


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
    todo = set(range(len(sizes)))
    scopes = list(map(set, scopes))
    steps = []
    while todo:
        def cost(i):
            axes = set.union({i}, *(s for s in scopes if i in s))
            return prod(sizes[j] for j in axes), len(axes), i, axes
        cells, _, i, axes = min(map(cost, todo))
        if cells > budget:
            raise BudgetError(f'join of {cells} cells exceeds budget')
        budget -= cells
        todo.remove(i)
        scopes = [s for s in scopes if i not in s] + [axes-{i}]
        steps.append((i, tuple(sorted(axes)), cells))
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


def eliminate(domains, scores, gates, maximum, budget, backend):
    sizes = tuple(map(len, domains))
    tables = [(f.axes, f.values, (1,)*len(f.values)) for f in scores]
    tables.extend((f.axes, (0,)*len(f.values), tuple(int(bool(x)) for x in f.values)) for f in gates)
    steps = schedule(sizes, [x[0] for x in tables], budget)
    # Each intermediate count describes choices of a disjoint set of eliminated
    # axes. Their product, and the sum over the current axis, fit under this bound.
    fits = (prod(sizes) < 1 << 63 and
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
        witness = tuple(d[digits[i]] for i,d in enumerate(domains))
    stats = dict(method='numpy-int64' if np is not None else 'python-int',
                 order=[i for i,_,_ in steps], peak_cells=peak,
                 joined_cells=sum(s[2] for s in steps))
    return Answer(val if count else None, count, witness), stats
