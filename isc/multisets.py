"""Discover shared bounded-sum polynomials and check external proposals.

A request is (capacities, target). Coordinates are distinguishable, copies
within a coordinate are interchangeable. No dependency is required.
"""
from collections import Counter, defaultdict
from itertools import accumulate
from math import comb, prod
import sys


def flint_row(caps):
    """Optional python-flint backend. The caller checks its output."""
    from flint import fmpz_poly
    factors = [fmpz_poly([1] * (c + 1)) ** n for c,n in Counter(caps).items()]
    factors.sort(key=len)
    row = fmpz_poly([1])
    for factor in factors:
        row *= factor
    return [int(v) for v in row]


def checked(caps, row):
    """Deterministic polynomial certificate for a bounded, validated core.

    Pack an entire histogram at B > product(c+1). Test the integer identity
    Q(B) (B-1)^d = product(B^(c+1)-1) by shifts. No probabilistic testing.
    """
    if type(row) not in (tuple, list) or len(row) != sum(caps)+1:
        return False
    mass = prod(c+1 for c in caps)
    width = (mass.bit_length()+7)//8
    if any(type(x) is not int or not 0 <= x <= mass for x in row):
        return False
    # If GMP is already loaded, reuse its faster large shifts. No import
    # cost or library requirement for a caller using just Python integers.
    cls = getattr(sys.modules.get('gmpy2'), 'mpz', int)
    if not hasattr(cls, 'from_bytes'):
        cls = int
    got = cls.from_bytes(b''.join(x.to_bytes(width, 'little') for x in row), 'little')
    rhs = cls(1)
    shift = 8 * width
    for c in caps:
        got = (got << shift) - got
        rhs = (rhs << (shift * (c + 1))) - rhs
    return got == rhs


def _prefix(caps, k):
    row = [1] + [0]*k
    for c in caps:
        row = list(accumulate(row))
        h = c+1
        if h <= k:
            row[h:] = [x-y for x,y in zip(row[h:],row)]
    return row


def _correct(read, extras, k):
    # Each missing upper bound contributes a factor (1-z^(c+1)).
    if not extras:
        return read(k)
    c = extras[-1]
    tail = extras[:-1]
    value = _correct(read, tail, k)
    if c < k:
        value -= _correct(read, tail, k-c-1)
    return value


def _recover(row, removed, added, k):
    # Undo a factor 1-z^h by reading only the progression k,k-h,...
    if len(removed) == len(added) == 2:
        # Fuse the common two-factor case without building the stencil.
        a,b = removed[0]+1, removed[1]+1
        u,v = added[0]+1, added[1]+1
        total = 0
        for i in range(k,-1,-a):
            for j in range(i,-1,-b):
                total += row[j]
                if j >= u:
                    total -= row[j-u]
                if j >= v:
                    total -= row[j-v]
                if j >= u+v:
                    total += row[j-u-v]
        return total
    if not removed:
        return _correct(row.__getitem__, added, k)
    tail = removed[:-1]
    return sum(_recover(row, tail, added, j)
               for j in range(k, -1, -removed[-1]-1))


def _edits(base, shape):
    # Merge two sorted multisets without allocating two count maps.
    old, new = [], []
    i = j = 0
    n = len(base)
    while i < n and j < n:
        if base[i] == shape[j]:
            i += 1
            j += 1
        elif base[i] < shape[j]:
            old.append(base[i])
            i += 1
        else:
            new.append(shape[j])
            j += 1
    return tuple(old) + base[i:], tuple(new) + shape[j:]


def _anchor(shapes, keys, cost):
    # A median inventory can be a polynomial nobody requested.
    # It is only a performance guess. Exact factor differences determine
    # the correction regardless of how the anchor was chosen.
    if len(shapes) < 4:
        return None
    d = len(shapes[0])
    k = max(max(keys[c]) for c in shapes)
    estimate = d*(k+1)
    if estimate >= cost:
        return None
    # For each capacity, estimate its original multiplicity by majority.
    # This survives values moving many places in the sorted list. If the
    # resulting dimension is wrong, medians by sorted position preserve it.
    layers = Counter()
    for c in shapes:
        copies = 0
        previous = None
        for x in c:
            copies = copies+1 if x == previous else 1
            layers[x,copies] += 1
            previous = x
    base = tuple(sorted(x for (x,_),n in layers.items() if n*2 > len(shapes)))
    if len(base) != d:
        base = tuple(sorted(col)[len(shapes)//2] for col in zip(*shapes))
    edits = {}
    for c in shapes:
        removed, added = _edits(base, c)
        m = len(removed)
        if m > 3:
            return None
        # Number of tuples of nonnegative shift counts with weighted sum <= k.
        reads = comb(k//(min(removed)+1)+m,m) if m else 1
        estimate += len(keys[c]) * reads * (1<<m)
        if estimate >= cost:
            return None
        edits[c] = removed, added
    return (base, shapes, k, edits), estimate


def _groups(keys):
    # Discover common factors across different inventories. Keep the
    # remaining signed expansion small.
    by_size = defaultdict(list)
    for caps in keys:
        by_size[len(caps)].append(caps)
    for d, shapes in by_size.items():
        # For large batches first test the stronger single-anchor discount.
        # Do not construct a forest of partial plans just to discard them.
        if len(shapes) >= 16:
            ceiling = sum((max(keys[c])+1)*d for c in shapes)//6
            trial = _anchor(shapes, keys, ceiling)
            if trial is not None:
                job, cost = trial
                # A simple intersection can be cheaper for a common core.
                missing = Counter()
                for rem,_ in job[3].values():
                    missing |= Counter(rem)
                    if len(missing) > 5:
                        break
                if missing.total() > 5:
                    yield [job],cost
                    continue
        common = None
        parts = []
        for shape in sorted(shapes):
            counts = Counter(shape)
            meet = counts if common is None else common & counts
            if common is not None and d-meet.total() > 5:
                parts.append((tuple(common.elements()),cluster))
                common = None
            if common is None:
                common = counts
                cluster = []
            else:
                common = meet
            cluster.append(shape)
        parts.append((tuple(common.elements()),cluster))
        jobs, work = [], 0
        for base, cluster in parts:
            k = max(max(keys[c]) for c in cluster)
            cost = (k+1)*d + sum(len(keys[c]) for c in cluster)*(1<<(d-len(base)))
            single = sum((max(keys[c])+1)*d for c in cluster)
            if len(cluster) > 1 and cost < single:
                jobs.append((base,cluster,k,None))
                work += cost
            else:
                jobs.extend((c,[c],max(keys[c]),None) for c in cluster)
                work += single
        choice = _anchor(shapes, keys, work) if len(jobs)>1 else None
        if choice is None:
            yield jobs,work
        else:
            yield [choice[0]],choice[1]


def _certifiable(caps):
    # Upper bound on all packed bits shifted, including the check factors.
    bits = (sum(c.bit_length() for c in caps)+8) * (1+sum(caps)+len(caps))
    return bits <= 8_000_000 and bits*len(caps) <= 600_000_000


def _route(caps, k, propose, auto):
    if propose is None:
        return 'no-loaded-backend' if auto else 'disabled'
    if not caps or not _certifiable(caps):
        return 'certificate-budget'
    if auto:
        if len(caps)*(k+1) < 1500:
            return 'small-table'
        if sum(caps)*2 > 5*k:
            return 'short-tail'
        distinct = len(set(caps))
        if distinct > 12 or len(caps) < 3*distinct:
            return 'few-repeated-factors'
        max_bits = 560 if 'gmpy2' in sys.modules else 190
        if sum(c.bit_length() for c in caps) > max_bits:
            return 'expensive-check'
    return 'check-proposal'


_AUTO = object()


def counts(requests, *, propose=_AUTO, report=None, budget=2_000_000):
    """Return exact integer counts in order, or None on an unsupported batch.

    Supply a trusted callable taking an immutable tuple of caps and returning
    the full low-to-high list of Python coefficients. Treat answers as
    untrusted. None disables delegation. Never enumerate a refused request.
    """
    if (type(requests) not in (tuple,list) or type(budget) is not int
            or budget < 1 or len(requests) > budget):
        return None
    stats = Counter()
    plans = []
    auto = propose is _AUTO
    if report is not None:
        report.clear()
    if auto and 'flint' not in sys.modules:
        propose = None
    values = []
    keys = defaultdict(dict)
    sparse = defaultdict(list)
    work = 0
    size = 0
    for req in requests:
        if type(req) not in (tuple,list) or len(req)!=2:
            return None
        raw,k = req
        if (type(raw) not in (tuple,list) or type(k) is not int
                or len(raw) > budget-size):
            return None
        size += len(raw)
        if any(type(c) is not int or c < 0 for c in raw):
            return None
        total = sum(raw)
        if k < 0 or k > total or k == 0 or k == total:
            values.append(int(0 <= k <= total))
            stats['boundary'] += 1
            continue
        # Each solution x maps to c-x. Large caps are invisible below k.
        k = min(k, total-k)
        caps = tuple(sorted(c for c in raw if c))
        # With at most four binding caps correct an unbounded count
        # directly, without allocating a row proportional to the target.
        d = len(caps)
        if d <= 4 or caps[4] >= k:
            short = tuple(c for c in caps[:4] if c < k)
            key = (d, short, k)
            if key not in sparse:
                work += (1<<len(short)) * min(k+1,d) * max(1,k.bit_length()//64)
                if work > budget:
                    return None
            sparse[key].append(len(values))
            values.append(None)
            continue
        keys[caps].setdefault(k, []).append(len(values))
        values.append(None)

    jobs = []
    for group, cost in _groups(keys):
        jobs.extend(group)
        work += cost
        if work > budget:
            return None

    for (d, short, k), indexes in sparse.items():
        value = _correct(lambda j: comb(j+d-1, d-1), short, k)
        for i in indexes:
            values[i] = value
    for base, cluster, k, edits in jobs:
        missing = len(cluster[0])-len(base)
        effective = tuple(min(c,k) for c in base)
        # A short tail or a tiny table rarely repays a full polynomial.
        reason = _route(effective, k, propose, auto)
        use = reason == 'check-proposal'
        row = None
        method = 'prefix'
        if use:
            try:
                proposal = (flint_row if auto else propose)(effective)
                # Check and use the very same immutable coefficient snapshot.
                if type(proposal) in (list,tuple) and len(proposal)==sum(effective)+1:
                    snapshot = tuple(proposal)
                    if checked(effective, snapshot):
                        row = list(snapshot[:k+1])
                        row.extend([0]*(k+1-len(row)))
                        method = 'checked-flint' if auto else 'checked-plugin'
                if row is None:
                    stats['rejected'] += 1
            except ImportError:
                if auto:
                    propose = None
                stats['unavailable'] += 1
            except Exception:
                stats['rejected'] += 1
        if row is None:
            row = _prefix(effective, k)
        for _ in range(missing):
            row = list(accumulate(row))
        common = Counter(base)
        for shape in cluster:
            extra = tuple((Counter(shape)-common).elements()) if missing else ()
            for target, indexes in keys[shape].items():
                v = (_correct(row.__getitem__, extra, target) if edits is None else
                     _recover(row, *edits[shape], target))
                for j in indexes:
                    values[j] = v
        stats[method] += 1
        plans.append(dict(method=method, shapes=len(cluster), core_size=len(base),
                          strategy='anchor' if edits is not None else
                                   'intersection' if missing else 'direct',
                          max_edits=max(len(r) for r,_ in edits.values()) if edits else missing,
                          through=k, decision=reason))
    if report is not None:
        report.update(requests=len(values), dense_shapes=len(keys), sparse=len(sparse),
                      distinct=len(sparse)+sum(map(len,keys.values())),
                      plans=plans, work=work, **stats)
    return values


def from_sympy(queries, report):
    """Strict subset of nC(bag, k) with replacement=False. No iterators."""
    if type(queries) not in (list, tuple) or len(queries) > 100_000:
        return None
    args = []
    size = 0
    for item in queries:
        if type(item) not in (list,tuple) or len(item) != 2:
            return None
        bag, k = item
        if type(k) is not int or type(bag) not in (str, list, tuple, dict):
            return None
        size += len(bag)
        if size > 2_000_000 or not bag:
            return None
        if type(bag) is not str and any(type(x) not in (str,int) for x in bag):
            return None
        caps = tuple(bag.values() if type(bag) is dict else Counter(bag).values())
        if type(bag) is dict and any(type(x) is not int or x <= 0 for x in caps):
            return None
        if not 0 <= k <= sum(caps):
            return None
        args.append((caps,k))
    return counts(args, report=report)
