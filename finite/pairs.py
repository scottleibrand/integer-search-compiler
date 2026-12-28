"""Count a union histogram using only connected selections of exceptional pairs.

Each qualifying row partitions the labels into singletons and pairs, each
with weight one. All other multiplicity in that row belongs to the empty
choice. Arbitrary small core rows are allowed. See PAIRS.md for the proof.
"""
from collections import Counter, defaultdict
from itertools import product
from math import comb, prod
from .frontend import BudgetError


def _bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def _kind(row, valid):
    used, pairs = 0, []
    for m,w in row.items():
        if m == 0:
            continue
        if w != 1 or (m & used) or m.bit_count() > 2:
            return None
        used |= m
        if m & (m-1):
            pairs.append(m)
    return pairs if used == valid else None


def _splits(s):
    # Proper subsets containing the least color.
    pivot = s & -s
    t = (s-1) & s
    while t:
        if t & pivot:
            yield t
        t = (t-1) & s


def _connected(edges, budget):
    # Grow a connected tuple in all possible orders, deduplicating before
    # advancing a level. A single label meets at most one edge per row.
    n = len(edges)
    index = [{b:e for e in row for b in _bits(e)} for row in edges]
    level = {(1<<i, (0,)*i+(e,)+(0,)*(n-1-i)) for i,row in enumerate(edges) for e in row}
    seen = len(level)
    while level:
        if seen > budget:
            raise BudgetError('too many connected tuples')
        nxt = set()
        for colors,t in level:
            support = 0
            for e in t:
                support |= e
            yield colors,t,support
            for i,e in enumerate(t):
                if e:
                    continue
                for b in _bits(support):
                    f = index[i].get(b)
                    if f:
                        nxt.add((colors | (1<<i), t[:i]+(f,)+t[i+1:]))
                        if len(nxt)+seen > budget:
                            raise BudgetError('too many connected tuples')
        level = nxt
        seen += len(level)


def _interaction(t, bits):
    # F(A) = Z^|union(A)| at Z = 2^bits. Invert the component recurrence.
    es = [e for e in t if e]
    support = [0]*(1<<len(es))
    f = [1]*len(support)
    k = [0]*len(support)
    for s in range(1,len(support)):
        b = s & -s
        support[s] = support[s-b] | es[b.bit_length()-1]
        f[s] = 1 << (bits*support[s].bit_count())
        k[s] = f[s] - sum(k[a]*f[s-a] for a in _splits(s))
    return k[-1]


def _table(edges, bits, budget):
    # Index connected terms by their touched labels. Group equal coefficients
    # so that a core assignment only needs a few intersections and popcounts.
    bans = defaultdict(int)
    terms = defaultdict(int)
    full = 0
    for i,(s,t,support) in enumerate(_connected(edges,budget)):
        flag = 1<<i
        full |= flag
        for b in _bits(support):
            bans[b] |= flag
        terms[s,_interaction(t,bits)] |= flag
    return full,bans,[(s,w,positions) for (s,w),positions in terms.items()]


def _packed(core, edges, bits, budget):
    full,bans,terms = _table(edges,bits,budget)
    size = 1<<len(edges)
    splits = [list(_splits(s)) for s in range(size)]
    sums = defaultdict(lambda: [0]*size)
    for used,n in core:
        ok = full
        for b in _bits(used):
            ok &= ~bans[b]
        k = [0]*size
        for s,w,positions in terms:
            k[s] += w*(ok & positions).bit_count()
        f = [1]*size
        dest = sums[used.bit_count()]
        dest[0] += n
        for s in range(1,size):
            f[s] = k[s]+sum(k[a]*f[s-a] for a in splits[s])
            dest[s] += n*f[s]
    return sums


def _single(hist, total):
    k = len(hist)-1
    # A formal row with one of each singleton, empty weight total-k.
    for j in reversed(range(k+1)):
        hist[j] = hist[j]*(total-k+j) + (hist[j-1]*(k-j+1) if j else 0)


def _core(rows, budget, max_parts):
    """Stream partial unions in disjoint parts through a single edge table."""
    rows = sorted(rows,key=len)
    split = 0
    parts = 1
    while split < len(rows) and parts*len(rows[split]) <= max_parts:
        parts *= len(rows[split])
        split += 1
    for assignment in product(*(row.items() for row in rows[:split])):
        mask,weight = 0,1
        for m,w in assignment:
            mask |= m
            weight *= w
        core = {mask:weight}
        for row in rows[split:]:
            nxt = Counter()
            for u,n in core.items():
                for m,w in row.items():
                    nxt[u|m] += n*w
                    if len(nxt)>budget:
                        raise BudgetError('too many core unions')
            core = nxt
        yield from core.items()


def _pair_histogram(rows, valid, budget=200_000, max_parts=1):
    """Return exact counts by total hits, or None when no pair plan applies.

    Internal entry point. Inputs have passed union_histogram validation.
    """
    data = [(row,_kind(row,valid)) for row in rows]
    pairs = [(sum(row.values()),es) for row,es in data if es]
    if not 2 <= len(pairs) <= 4:
        return None
    regular = [sum(row.values()) for row,es in data if es == []]
    core_rows = [row for row,es in data if es is None]
    core = _core(core_rows,budget,max_parts)
    k = valid.bit_count()
    edges = [es for _,es in pairs]
    # Decode only the nonnegative sums, never intermediate signed terms.
    bound = prod(sum(row.values()) for row in core_rows)*prod(map(len,edges))
    bits = bound.bit_length()
    sums = _packed(core,edges,bits,budget)
    result = [0]*(k+1)
    for s in range(1<<len(pairs)):
        hist = [0]*(k+1)
        for h,values in sums.items():
            coeff = values[s]
            for r in range(min(k-h,2*s.bit_count())+1):
                n = coeff & ((1<<bits)-1)
                coeff >>= bits
                if n:
                    for j in range(r+1):
                        hist[h+j] += (-1 if j&1 else 1)*n*comb(r,j)
            if coeff:
                raise ArithmeticError('invalid pair coefficient')
        for i,(q,_) in enumerate(pairs):
            if not (s>>i)&1:
                _single(hist,q)
        result = [a+b for a,b in zip(result,hist)]
    for q in regular:
        _single(result,q)
    if min(result)<0 or sum(result)!=prod(sum(row.values()) for row in rows):
        raise ArithmeticError('invalid histogram mass')
    return tuple(result)
