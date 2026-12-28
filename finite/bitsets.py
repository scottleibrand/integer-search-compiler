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
        heads = range(len(f.values)//width)
        if not tail:
            masks = [all_bits if f.values[h] else 0 for h in heads]
        elif width*right > 64*budget or width > 4096:
            # Avoid a quadratic allocation when every suffix has its own group.
            ids = [flat(tail, dict(enumerate(ds, cut)), sizes)
                   for ds in coordinates(range(cut,n))]
            masks = []
            for h in heads:
                buf = bytearray((right+7)//8)
                for k, j in enumerate(ids):
                    if f.values[h*width+j]:
                        buf[k//8] |= 1 << (k%8)
                masks.append(int.from_bytes(buf, 'little'))
        else:
            groups = [0]*width
            for k, digits in enumerate(coordinates(range(cut,n))):
                j = flat(tail, dict(enumerate(digits,cut)), sizes)
                groups[j] |= 1 << k
            masks = [sum(bits for j,bits in enumerate(groups) if f.values[h*width+j])
                     for h in heads]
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


def optimize(domains, sizes, scores, masks, width, cut, maximum, budget):
    """Keep all tied suffixes via binary digits of their ordered score ranks."""
    from .solve import Answer
    best = rank = None
    ways = 0

    def consider(value, count, at):
        nonlocal best, ways, rank
        if best is None or (value > best if maximum else value < best):
            best, ways, rank = value, count, at
        elif best == value:
            ways += count

    if any(f.axes and f.axes[0] < cut <= f.axes[-1] for f in scores):
        # A cross-term prevents sharing the suffix order. Bound the exact fallback.
        survivors = sum(m.bit_count() for m in masks)
        if survivors * len(scores) > budget:
            raise BudgetError('scoring survivors individually exceeds budget')
        method = dict(scoring='individual', evaluated=survivors)
        indices = tuple(range(n) for n in sizes)
        for i, mask in enumerate(masks):
            while mask:
                bit = mask & -mask
                at = i*width + bit.bit_length()-1
                key = decode(indices, at)
                consider(sum(f.values[flat(f.axes, key, sizes)] for f in scores), 1, at)
                mask -= bit
    else:
        def subtotals(axes, terms):
            for digits in product(*(range(sizes[i]) for i in axes)):
                key = dict(zip(axes, digits))
                yield sum(f.values[flat(f.axes, key, sizes)] for f in terms)

        a = [f for f in scores if not f.axes or f.axes[-1] < cut]
        b = [f for f in scores if f.axes and f.axes[0] >= cut]
        suffix = list(subtotals(range(cut, len(sizes)), b))
        ranks = {v:i for i,v in enumerate(sorted(set(suffix), reverse=maximum))}
        planes = [bytearray((width+7)//8) for _ in range((len(ranks)-1).bit_length())]
        for j, value in enumerate(suffix):
            r = ranks[value]
            while r:
                bit = r & -r
                planes[bit.bit_length()-1][j//8] |= 1 << (j%8)
                r -= bit
        planes = [int.from_bytes(x, 'little') for x in reversed(planes)]
        method = dict(scoring='suffix ranks', rank_bits=len(planes), evaluated=len(masks)+width)
        for i, value in enumerate(subtotals(range(cut), a)):
            mask = masks[i]
            if not mask:
                continue
            for ones in planes:
                # Prefer smaller rank. If all remaining bits are ones, keep them all.
                mask = (mask & ~ones) or mask
            j = (mask & -mask).bit_length()-1
            consider(value+suffix[j], mask.bit_count(), i*width+j)
    return Answer(best, ways, None if rank is None else decode(domains, rank)), method
