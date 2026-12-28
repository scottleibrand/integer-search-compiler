"""Exact histogram of a union of masks, with one witness per occupied bin."""
from dataclasses import dataclass
from math import gcd, prod

from .frontend import BudgetError


@dataclass(frozen=True)
class Coverage:
    counts: tuple
    choices: tuple
    peak: int
    exceptional: int


def union_counts(rows, valid, budget=200_000):
    """Each independent choice maps a mask to its positive integer multiplicity.

    Keep actual unions for exceptional rows. Once every remaining row offers
    every single bit at equal weight, cardinality alone is a sufficient state.
    """
    if type(valid) is not int or valid < 0 or valid.bit_length() > 64:
        raise ValueError('expected a nonnegative mask of at most 64 bits')
    bits = [1 << i for i in range(valid.bit_length()) if valid >> i & 1]
    k = len(bits)
    special, regular = [], []
    for i, options in enumerate(rows):
        if not options or any(type(m) is not int or m < 0 or m & ~valid or
                              type(w) is not int or w <= 0 for m,w in options.items()):
            raise ValueError('each row needs positive weights on valid masks')
        weight = options.get(bits[0], 0) if bits else 0
        if all(m == 0 or m in bits for m in options) and all(options.get(b,0)==weight for b in bits):
            regular.append((i, options.get(0,0), weight))
        else:
            special.append((i, options))

    # Chains share their prefixes. Keep one representative, with no promise of minimality.
    exact = {0: (1, None)}
    peak = 1
    for i, options in special:
        nxt = {}
        for union, (n, chain) in exact.items():
            for mask,w in options.items():
                u = union | mask
                if u not in nxt:
                    if len(nxt) >= budget:
                        raise BudgetError('too many distinct unions')
                    nxt[u] = (0, (i, mask, chain))
                total, witness = nxt[u]
                nxt[u] = total+n*w, witness
        exact = nxt
        peak = max(peak, len(nxt))
    states = {}
    for u, (n, chain) in exact.items():
        j = u.bit_count()
        total, first, witness = states.get(j, (0,u,chain))
        states[j] = total+n, first, witness
    for i, empty, w in regular:
        nxt = {}
        for j, (n,u,chain) in states.items():
            for delta, weight in ((0, empty+j*w), (1, (k-j)*w)):
                if weight:
                    if j+delta not in nxt:
                        mask = (valid ^ u) if delta else (0 if empty else u)
                        bit = mask & -mask
                        nxt[j+delta] = (0, u|bit, (i,bit,chain))
                    total, first, witness = nxt[j+delta]
                    nxt[j+delta] = total+n*weight, first, witness
        states = nxt
        peak = max(peak, len(states))

    counts = [0]*(k+1)
    choices = [None]*(k+1)
    for j,(n,_,chain) in states.items():
        counts[j] = n
        chosen = [0]*(len(special)+len(regular))
        while chain is not None:
            i, mask, chain = chain
            chosen[i] = mask
        choices[j] = tuple(chosen)
    return Coverage(tuple(counts), tuple(choices), peak, len(special))


@dataclass(frozen=True)
class Period:
    length: int
    counts: tuple
    passing: int
    witnesses: tuple
    peak_states: int
    exceptional_moduli: int


def period_rows(plan, valid=None):
    """Build mask rows for evaluation and certificate export."""
    s, qs = plan.spec, plan.qs
    valid = s.mask if valid is None else valid
    if type(valid) is not int or valid < 0 or valid & ~s.mask:
        raise ValueError('valid mask outside scan')
    rows, representatives = [], []
    for q in qs:
        g = gcd(s.scale, q)
        m = q//g
        inv = pow(s.scale//g, -1, m)
        hits = {}
        for j, shift in enumerate(s.shifts):
            if valid >> j & 1 and (shift-s.bias) % g == 0:
                x = ((shift-s.bias)//g * inv) % m
                hits[x] = hits.get(x,0) | (1 << j)
        # Distinct x residues with a hit have disjoint nonempty masks.
        options = {mask:g for mask in hits.values()}
        reps = {mask:x for x,mask in hits.items()}
        if len(hits) < m:
            options[0] = q - g*len(hits)
            reps[0] = next(i for i in range(len(hits)+1) if i not in hits)
        rows.append(options)
        representatives.append(reps)

    return valid,rows,representatives


def period_summary(plan, valid=None, budget=200_000):
    """Count all x mod product(q), for a single fixed validity mask."""
    s, qs = plan.spec, plan.qs
    valid,rows,representatives = period_rows(plan,valid)
    summary = union_counts(rows, valid, budget)
    length = prod(qs)
    if sum(summary.counts) != length:
        raise ArithmeticError('lost multiplicity')
    # Distinct primes give pairwise coprime prime powers. Merge witnesses in
    # the original row order even if the counting plan reordered the choices.
    columns = []
    for q in qs:
        part = length//q
        columns.append(part*pow(part,-1,q))
    witnesses = tuple(None if choice is None else
                      sum(k*r[m] for k,r,m in zip(columns,representatives,choice,strict=True)) % length
                      for choice in summary.choices)
    return Period(length, summary.counts, sum(summary.counts[s.need:]), witnesses,
                  summary.peak, summary.exceptional)
