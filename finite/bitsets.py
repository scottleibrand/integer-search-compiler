"""Join additive inequalities by intersecting exact sets of compatible suffixes."""
from itertools import product
from math import prod
from .frontend import BudgetError
from .solve import flat


def rows(sizes, gates, limits, budget):
    n = len(sizes)
    choices = []
    for cut in range(n+1):
        left = prod(sizes[:cut])
        right = prod(sizes[cut:])
        if left + right + left*((right+63)//64) > budget:
            continue
        if any(f.axes and f.axes[0] < cut <= f.axes[-1] for rule in limits for f in rule.terms):
            continue
        choices.append((max(left, right), left+right, cut, left, right))
    if not choices:
        raise BudgetError('no affordable ordered split for these inequalities')
    _, _, cut, left, right = min(choices)
    all_bits = (1 << right)-1
    allow = [all_bits]*left

    def coordinates(axes):
        return product(*(range(sizes[i]) for i in axes))

    # For an ordinary local predicate, group suffixes by only the suffix
    # coordinates the predicate sees. One mask covers each prefix projection.
    gate_checks = 0
    for f in sorted(gates, key=lambda f: len(f.values)):
        head = tuple(i for i in f.axes if i < cut)
        tail = tuple(i for i in f.axes if i >= cut)
        width = prod(sizes[i] for i in tail)
        if tail:
            groups = [0]*width
            for k, digits in enumerate(coordinates(range(cut,n))):
                j = flat(tail, dict(enumerate(digits,cut)), sizes)
                groups[j] |= 1 << k
        else:
            groups = [all_bits]
        masks = [sum(bits for j,bits in enumerate(groups) if f.values[h*width+j])
                 for h in range(len(f.values)//width)]
        for i, digits in enumerate(coordinates(range(cut))):
            if allow[i]:
                allow[i] &= masks[flat(head, digits, sizes)]
        gate_checks += len(f.values)

    def totals(axes, terms):
        for digits in coordinates(axes):
            key = dict(zip(axes, digits))
            yield sum(f.values[flat(f.axes, key, sizes)] for f in terms)

    # Compare each distinct prefix subtotal with a single sorted sweep.
    partials = 0
    for rule in limits:
        if not any(allow):
            break
        a = [f for f in rule.terms if not f.axes or f.axes[-1] < cut]
        b = [f for f in rule.terms if f.axes and f.axes[0] >= cut]
        prefix = sorted((rule.cap-v, i) for i,v in enumerate(totals(range(cut), a)) if allow[i])
        suffix = sorted((v,j) for j,v in enumerate(totals(range(cut,n), b)))
        partials += left + right
        bits = k = 0
        for cap, i in prefix:
            while k < right and suffix[k][0] <= cap:
                bits |= 1 << suffix[k][1]
                k += 1
            allow[i] &= bits
    stats = dict(method='bitsets', split=cut, rows=left, columns=right,
                 local_predicate_cells=gate_checks, partial_sums=partials)
    return allow, right, stats


def decode(domains, rank):
    values = []
    for axis in reversed(domains):
        rank, d = divmod(rank, len(axis))
        values.append(axis[d])
    return tuple(reversed(values))
