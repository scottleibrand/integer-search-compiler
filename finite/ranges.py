"""Group local dependencies and count additive-limit searches by max and sum."""
from array import array
import ctypes as C
from itertools import product
from math import prod
from operator import add, index
from pathlib import Path

from .cache import load
from .frontend import BudgetError
from .solve import flat


def _groups(plan):
    groups = [{i} for i in range(len(plan.sizes))]
    factors = plan.gates + tuple(t for rule in plan.limits for t in rule.terms)
    for t in factors:
        if len(t.axes) < 2:
            continue
        linked = [g for g in groups if g.intersection(t.axes)]
        groups = [g for g in groups if g not in linked] + [set.union(*linked)]
    return sorted(tuple(sorted(g)) for g in groups)


def _metric(sizes, data):
    if data is None:
        return [(0,)*n for n in sizes]
    rows = [tuple(map(index, row)) for row in data]
    if tuple(map(len, rows)) != sizes or any(min(row) < 0 for row in rows):
        raise ValueError('expected nonnegative integers for every domain position')
    return rows


def _blocks(plan, levels, weights):
    # Fuse connected local predicates and multi-coordinate terms. A grouped
    # row still represents one original tuple, including repeated values.
    sizes = plan.sizes
    caps = [rule.cap-sum(t.values[0] for t in rule.terms if not t.axes)
            for rule in plan.limits]
    if any(not t.axes and not t.values[0] for t in plan.gates):
        return None, caps
    groups = _groups(plan)
    left = plan.budget
    blocks = []
    for axes in groups:
        left -= prod(sizes[i] for i in axes)
        if left < 0:
            raise BudgetError('local component products exceed budget')
        gates = [t for t in plan.gates if t.axes and t.axes[0] in axes]
        terms = [[t for t in rule.terms if t.axes and t.axes[0] in axes]
                 for rule in plan.limits]
        projections = {t.axes: [] for ts in terms for t in ts}
        metrics = []
        for digits in product(*(range(sizes[i]) for i in axes)):
            pos = dict(zip(axes, digits))
            if all(t.values[flat(t.axes, pos, sizes)] for t in gates):
                left -= len(caps)+2
                if left < 0:
                    raise BudgetError('grouped columns exceed budget')
                metrics.append((max(levels[i][pos[i]] for i in axes),
                                sum(weights[i][pos[i]] for i in axes)))
                for scope, addresses in projections.items():
                    addresses.append(flat(scope, pos, sizes))
        if not metrics:
            return None, caps
        columns = []
        for j, ts in enumerate(terms):
            column = [0]*len(metrics)
            for t in ts:
                values = map(t.values.__getitem__, projections[t.axes])
                column = list(map(add, column, values))
            lo = min(column)
            caps[j] -= lo
            columns.append([v-lo for v in column])
        blocks.append((metrics, columns))
    return blocks, caps


def counts(plan, *, levels=None, weights=None, width=8192, cache=True):
    """Histogram keyed by (maximum level, sum of weights), omitting zeroes."""
    levels = _metric(plan.sizes, levels)
    weights = _metric(plan.sizes, weights)
    if type(width) is not int or not 1 <= width <= 65536:
        raise ValueError('expected a suffix width between 1 and 65536')
    height = 1+max((max(row) for row in levels), default=0)
    stride = 1+sum(map(max, weights))
    budget = min(plan.budget, 2**30)
    if height*stride > budget or len(plan.sizes) > 256 or plan.budget > 2**30:
        raise BudgetError('histogram or axis count exceeds limit')
    blocks, caps = _blocks(plan, levels, weights)
    if blocks is None or any(b < 0 for b in caps):
        return {}
    if not blocks:
        return {(0,0): 1}
    spans = [sum(max(cols[j]) for m,cols in blocks) for j in range(len(caps))]
    active = [j for j,b in enumerate(caps) if b < spans[j]]
    if prod(len(m) for m,_ in blocks) >= 2**64:
        if height*stride==1 and 1 <= len(active) <= 2 and max(caps[j] for j in active)<2**63:
            return _sparse(blocks,caps,active,budget,cache)
        raise OverflowError('grouped count may exceed uint64')
    if not active and height*stride == 1:
        return {(0,0): prod(len(m) for m,_ in blocks)}
    if height*stride == 1 and 1 <= len(active) <= 4 and max(spans[j] for j in active) < 2**64:
        result = _box(blocks, caps, spans, active, budget, cache)
        if result is not None:
            return result
    if any(spans[j] >= 2**63 for j in active):
        raise OverflowError('normalized costs may exceed int64')
    # Select a suffix of low-variation groups. Each prefix query then
    # discards more ranges before consulting a single bitmap.
    def variation(block):
        metrics, cols = block
        return sum(max(cols[j])/spans[j] for j in active) / len(metrics).bit_length()
    blocks.sort(key=variation, reverse=True)
    cut = len(blocks)
    tail = 1
    while cut and tail*len(blocks[cut-1][0]) <= width:
        cut -= 1
        tail *= len(blocks[cut][0])
    if (tail*(len(active)+3) + height*stride +
            sum(len(m)*(len(active)+2) for m,c in blocks)) > budget:
        raise BudgetError('range tables exceed budget')
    buf = array('q', [caps[j] for j in active])
    for metrics, cols in blocks:
        buf.append(len(metrics))
        for k,(level, weight) in enumerate(metrics):
            buf.extend((level, weight))
            buf.extend(cols[j][k] for j in active)
    out = array('Q', [0]) * (stride*height)
    lib, _ = load(Path(__file__).with_name('ranges.cpp').resolve(), {}, True, '', cache)
    fn = lib.range_counts
    fn.argtypes = [C.c_int]*5+[C.POINTER(C.c_int64), C.POINTER(C.c_uint64)]
    fn.restype = C.c_int
    status = fn(len(blocks), len(active), cut, stride, budget,
                (C.c_int64*len(buf)).from_buffer(buf), (C.c_uint64*len(out)).from_buffer(out))
    if status:
        raise BudgetError('range mask budget exhausted')
    return {divmod(k, stride): count for k,count in enumerate(out) if count}


def _box(blocks, caps, spans, active, budget, cache):
    """Recognize up to two additive coordinates with lower and upper cutoffs."""
    forms = {}
    for j in active:
        # With minima subtracted, the negative of v becomes max(v)-v.
        pos = tuple(tuple(cols[j]) for _,cols in blocks)
        neg = tuple(tuple(hi-x for x in row) for row,hi in zip(pos,map(max,pos)))
        if pos in forms:
            forms[pos][1] = min(forms[pos][1], caps[j])
        elif neg in forms:
            forms[neg][0] = max(forms[neg][0], spans[j]-caps[j])
        elif len(forms)==2:
            return None
        else:
            forms[pos] = [0,caps[j]]
    if any(a>b for a,b in forms.values()):
        return {}
    if len(forms)==1:
        forms[tuple((0,)*len(m) for m,c in blocks)] = [0,0]
    left, right = [], []
    a = b = 1
    for i in sorted(range(len(blocks)), key=lambda k: -len(blocks[k][0])):
        size = len(blocks[i][0])
        if a <= b:
            left.append(i)
            a *= size
        else:
            right.append(i)
            b *= size
    if max(a,b) >= 2**28 or 2*a+4*b > budget:
        if a*b > budget*64:
            raise BudgetError('box halves exceed budget')
        return None
    x,y = forms
    data = array('Q', forms[x]+forms[y])
    for i in left+right:
        data.append(len(x[i]))
        for pair in zip(x[i], y[i]):
            data.extend(pair)
    lib, _ = load(Path(__file__).with_name('ranges.cpp').resolve(), {}, True, '', cache)
    fn = lib.box_count
    fn.argtypes = [C.c_int,C.c_int,C.POINTER(C.c_uint64),C.POINTER(C.c_uint64)]
    fn.restype = C.c_int
    result = C.c_uint64()
    if fn(len(blocks),len(left),(C.c_uint64*len(data)).from_buffer(data),C.byref(result)):
        raise BudgetError('could not allocate both halves')
    return {(0,0):result.value} if result.value else {}


def _sparse(blocks, caps, active, budget, cache):
    """Large products with one or two small tails. Exceeding a budget fails closed."""
    a = caps[active[0]]
    b = caps[active[1]] if len(active)>1 else 0
    groups = []
    for metrics, cols in blocks:
        xs = cols[active[0]]
        ys = cols[active[1]] if len(active)>1 else [0]*len(metrics)
        pairs = [(x,y) for x,y in zip(xs,ys) if x<=a and y<=b]
        if not pairs:
            return {}
        if len(pairs)>1 or pairs[0]!=(0,0):
            groups.append(pairs)
    def key(pairs):
        return max(x/(a+1)+y/(b+1) for x,y in pairs)
    groups.sort(key=key, reverse=True)
    order = groups[::2]+groups[1::2]
    data = array('Q',[0,a,0,b])
    for pairs in order:
        data.append(len(pairs))
        for pair in pairs:
            data.extend(pair)
    lib, _ = load(Path(__file__).with_name('ranges.cpp').resolve(), {}, True, '', cache)
    fn = lib.sparse_count
    fn.argtypes = [C.c_int]*3+[C.POINTER(C.c_uint64),C.POINTER(C.c_uint64)]
    fn.restype = C.c_int
    result = C.c_uint64()
    if fn(len(groups),(len(groups)+1)//2,budget//6,
          (C.c_uint64*len(data)).from_buffer(data),C.byref(result)):
        raise BudgetError('sparse half storage or traversal limit exceeded')
    return {(0,0):result.value} if result.value else {}
