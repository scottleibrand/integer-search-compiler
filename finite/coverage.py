"""Exact histogram of a union of masks, with one witness per occupied bin."""
from collections import Counter
from dataclasses import dataclass
from math import gcd, prod
from itertools import product

from .frontend import BudgetError


@dataclass(frozen=True)
class Coverage:
    counts: tuple
    choices: tuple
    peak: int
    exceptional: int


def _split_counts(rows, special, selected, valid, budget):
    """Fix entire rows. Project the remaining masks, preserving multiplicities."""
    remaining = [i for i in range(len(rows)) if i not in selected]
    counts = [0]*(valid.bit_count()+1)
    choices = [None]*len(counts)
    peak = 0
    for fixed in product(*(rows[i] for i in selected)):
        filled, weight = 0, 1
        for i,m in zip(selected,fixed):
            filled |= m
            weight *= rows[i][m]
        rest = valid ^ filled
        reduced, reps = [], []
        for i in remaining:
            table, orig = Counter(), {}
            for m,w in rows[i].items():
                table[m & rest] += w
                orig[m & rest] = m
            reduced.append(table)
            reps.append(orig)
        part = union_counts(reduced, rest, budget)
        peak = max(peak, part.peak)
        for j,n in enumerate(part.counts):
            if n == 0:
                continue
            k = filled.bit_count()+j
            counts[k] += weight*n
            if choices[k] is None:
                witness = [0]*len(rows)
                for i,m in zip(selected,fixed):
                    witness[i] = m
                for i,original,m in zip(remaining,reps,part.choices[j],strict=True):
                    witness[i] = original[m]
                choices[k] = tuple(witness)
    return Coverage(tuple(counts), tuple(choices), peak, len(special))


def _validate_mask(valid):
    if type(valid) is not int or valid < 0 or valid.bit_length() > 256:
        raise ValueError('expected a nonnegative mask of at most 256 bits')


def _validate_row(options, valid):
    if not options or any(type(m) is not int or m < 0 or m & ~valid or
                          type(w) is not int or w <= 0 for m,w in options.items()):
        raise ValueError('each row needs positive weights on valid masks')


def union_histogram(rows, valid, budget=200_000, *, method='auto', max_parts=1):
    """Counts only. Use a connected-pair plan for 2 to 4 matching rows.

    Auto falls back to the ordinary witness counter on unsupported shapes
    and on an exhausted pair budget. max_parts also splits the pair plan core.
    'native' requests a count-only pair kernel with automatic arithmetic.
    The budget times max_parts limits core assignments for this kernel.
    """
    if method not in ('auto','connected','states','native'):
        raise ValueError('expected auto, connected, states or native')
    if type(budget) is not int or budget < 1 or type(max_parts) is not int or max_parts < 1:
        raise ValueError('expected positive integer limits')
    if method=='native':
        from .word import compile_union
        rows = tuple(dict(r) for r in rows)
        try:
            return compile_union(rows,valid,budget=budget*max_parts)[0]
        except (BudgetError,OverflowError):
            # Unsupported widths or Cartesian cores use the unbounded path.
            # The pair specialization operates on arbitrary Python masks.
            from .pairs import _pair_histogram
            for options in rows:
                _validate_row(options,valid)
            result = _pair_histogram(rows,valid,budget,max_parts)
            if result is None:
                raise ValueError("expected two to four pair-partition rows")
            return result
    _validate_mask(valid)
    if method!='states':
        from .pairs import _pair_histogram
        rows = tuple(rows)
        for options in rows:
            _validate_row(options,valid)
        try:
            counts = _pair_histogram(rows,valid,budget,max_parts)
            if counts is not None:
                return counts
            if method=='connected':
                raise ValueError('expected two to four pair-partition rows')
        except BudgetError:
            if method=='connected':
                raise
    return union_counts(rows,valid,budget,max_parts=max_parts).counts


def union_counts(rows, valid, budget=200_000, *, max_parts=1):
    """Each independent choice maps a mask to its positive integer multiplicity.

    Keep labels only while future choices can distinguish them. The finite
    counter operates on Python integers, separately from native scan limits.
    For max_parts > 1, split on the cheapest exceptional rows that fit.
    The state budget applies separately to every part. No partial results.
    """
    if type(max_parts) is not int or max_parts < 1:
        raise ValueError('expected a positive integer part limit')
    if max_parts > 1:
        rows = tuple(rows)
    _validate_mask(valid)
    bits = [1 << i for i in range(valid.bit_length()) if valid >> i & 1]
    k = len(bits)
    special, regular = [], []
    for i, options in enumerate(rows):
        _validate_row(options,valid)
        weight = options.get(bits[0], 0) if bits else 0
        if all(m == 0 or m in bits for m in options) and all(options.get(b,0)==weight for b in bits):
            regular.append((i, options.get(0,0), weight))
        else:
            special.append((i, options))

    if max_parts > 1:
        selected = []
        parts = 1
        for i,options in sorted(special, key=lambda row: len(row[1])):
            if parts*len(options) > max_parts:
                break
            parts *= len(options)
            selected.append(i)
        if selected:
            return _split_counts(rows, special, selected, valid, budget)

    # A suffix can distinguish a label if a non-singleton touches it, or
    # if its singleton weight differs from the row's reference weight.
    # All other labels can be freely permuted in every remaining row.
    def sensitive(pair):
        _, options = pair
        live = 0
        for m in options:
            if m & (m-1):
                live |= m
        weights = Counter(options.get(b,0) for b in bits if not b & live)
        if weights:
            common = weights.most_common(1)[0][0]
            for b in bits:
                if options.get(b,0) != common:
                    live |= b
        return live

    # Process highly distinguishing rows first. The live set only shrinks.
    special.sort(key=lambda row: -sensitive(row).bit_count())
    suffix = [0]*(len(special)+1)
    for pos in reversed(range(len(special))):
        suffix[pos] = suffix[pos+1] | sensitive(special[pos])

    # Keep one actual union and witness per class. Choices on a label
    # outside the next live set only need to distinguish old from new hits.
    exact = {(0,0): (1,0,None)}
    peak = 1
    for pos, (i,options) in enumerate(special):
        future = suffix[pos+1]
        singles, other = {}, []
        for mask,w in options.items():
            if mask and not (mask & (mask-1)) and not (mask & future):
                singles[w] = singles.get(w,0) | mask
            else:
                other.append((mask,w))
        nxt = {}
        def add(mask,w):
            u = union | mask
            key = (u & future, u.bit_count())
            if key not in nxt:
                if len(nxt) >= budget:
                    raise BudgetError('too many distinct unions')
                nxt[key] = (0,u,(i,mask,chain))
            total, first, witness = nxt[key]
            nxt[key] = total+n*w, first, witness

        for n,union,chain in exact.values():
            for mask,w in other:
                add(mask,w)
            for w,mask in singles.items():
                old, new = mask & union, mask & ~union
                if old:
                    add(old & -old, w*old.bit_count())
                if new:
                    add(new & -new, w*new.bit_count())
        exact = nxt
        peak = max(peak, len(nxt))
    states = {j:state for (_,j),state in exact.items()}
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


def period_summary(plan, valid=None, budget=200_000, *, max_parts=1):
    """Count all x mod product(q), for a single fixed validity mask."""
    s, qs = plan.spec, plan.qs
    valid,rows,representatives = period_rows(plan,valid)
    summary = union_counts(rows, valid, budget, max_parts=max_parts)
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
