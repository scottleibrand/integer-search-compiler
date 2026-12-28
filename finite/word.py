"""Opt-in native count kernels. Only counts are projected, never control or keys."""
from array import array
import ctypes as C
from dataclasses import dataclass
from functools import lru_cache
from math import prod
from pathlib import Path

from .frontend import BudgetError

BASE = 1 << 64
MASK = BASE - 1


@lru_cache(maxsize=1)
def library():
    from .cache import load
    lib, info = load(Path(__file__).with_name("word.cpp").resolve(), {}, True, "", True)
    i, p = C.c_int, C.c_void_p
    if array('Q').itemsize != 8 or array('i').itemsize != 4 or C.sizeof(i) != 4:
        raise RuntimeError("unsupported C ABI")
    lib.word_prefix.argtypes = [i, i, p, i, i, i, p]
    lib.word_ranks.argtypes = [i, i, i, i, p, p]
    lib.word_weighted.argtypes = [C.c_uint64, i, p, i, i, p]
    lib.word_pairs.argtypes = [i, i, i, i, p, p, p, p, p, i]
    for f in (lib.word_prefix, lib.word_pairs, lib.word_ranks, lib.word_weighted):
        f.restype = i
    return lib, info


@dataclass(frozen=True)
class Arithmetic:
    bits: int
    reason: str
    total: int
    point_bound: int
    retried: bool = False


def _select(total, size, point, wide):
    if total >= BASE**2:
        raise OverflowError("native distribution exceeds two words")
    if not wide:
        if total < BASE:
            return Arithmetic(64, "mass", total, point)
        if point < BASE:
            return Arithmetic(64, "point", total, point)
        if total <= size * MASK:
            return Arithmetic(64, "check", total, point)
    return Arithmetic(128, "wide", total, point)


class _Table:
    def __init__(self, data, n):
        self.data, self.n = data, n

    def __len__(self):
        return self.n

    def __getitem__(self, i):
        if not 0 <= i < self.n:
            raise IndexError(i)
        if len(self.data) == self.n:
            return self.data[i]
        return self.data[i] + (self.data[self.n+i] << 64)


def _prefix(span, total, point, factors, budget, *, wide=False, query=None):
    """Factors are (denominator step, numerator shift). Both are positive.
    The frontend proves reflection, nonnegativity, mass and point bound.
    """
    single = query is not None
    # Do not expand an uncertain one-shot prefix to the entire support.
    a = _select(total, span+1, point, wide or (single and point >= BASE))
    k = query if single else span//2
    if k < 0 or k > span//2 or k >= 2**26 or (k+1)*max(1,len(factors)) > min(budget, 2**30):
        raise BudgetError("native prefix exceeds budget")
    steps = array('i')
    for w, shift in factors:
        if not 1 <= w <= shift:
            raise ValueError("invalid factor")
        if w <= k:
            steps.extend((w, min(k+1, shift)))
    lib, _ = library()
    lift = a.bits == 64 and total >= BASE
    n = 1 if single else k+1
    result = array('Q', [0]) * (n * (2 if lift or a.bits == 128 else 1))
    if lib.word_prefix(k, len(steps)//2, steps.buffer_info()[0], a.bits, lift, single,
                       result.buffer_info()[0]):
        raise MemoryError
    table = _Table(result, n)
    if not single:
        # C(k)+C(span-k-1) includes the middle bin exactly once.
        mass = table[k] + (table[span-k-1] if span else 0)
        if mass != total:
            if a.reason != "check":
                raise ArithmeticError("incorrect prefix mass")
            value, _ = _prefix(span,total,point,factors,budget,wide=True,query=query)
            return value, Arithmetic(128,"wide",total,point,True)
    if query is not None:
        return table[0 if single else query], a
    return table, a


def _parts(edges, budget):
    from .pairs import _connected, _splits
    # Coefficients, not digits of a wrapped packed integer. Repeated overlap
    # patterns share the same tuple of union sizes.
    groups, memo = {}, {}
    for s, t, support in _connected(edges, budget):
        es = [e for e in t if e]
        unions = [0] * (1 << len(es))
        for mask in range(1,len(unions)):
            bit = mask & -mask
            unions[mask] = unions[mask-bit] | es[bit.bit_length()-1]
        key = tuple(map(int.bit_count, unions))
        if key not in memo:
            polys = [[0]*9 for _ in key]
            for mask in range(1,len(key)):
                polys[mask][key[mask]] = 1
                for a in _splits(mask):
                    offset = key[mask-a]
                    for j in range(9-offset):
                        polys[mask][j+offset] -= polys[a][j]
            memo[key] = tuple(polys[-1])
        groups.setdefault((s, memo[key]), []).append(support)
    return groups


def _pack(groups, core, moments):
    bans, limits = {}, array("Q")
    meta = array("i",[int(moments),len(groups)])
    for (s,coeff), masks in groups.items():
        start = len(limits)
        for i in range(0,len(masks),64):
            chunk = masks[i:i+64]
            base = 64*len(limits)
            limits.append((1<<len(chunk))-1)
            for j, mask in enumerate(chunk):
                while mask:
                    b = mask & -mask
                    bans[b] = bans.get(b,0) | (1 << (base+j))
                    mask -= b
        meta.extend((s, start, len(limits), *coeff))
    if (len(limits)+6)*sum(map(len,core)) > 8_000_000:
        raise BudgetError("pair filter table too large")
    data = array("Q")
    for row in core:
        meta.append(len(row))
        for mask, weight in row.items():
            data.append(weight)
            data.extend((mask>>(64*i)) & MASK for i in range(5))
            blocked = 0
            while mask:
                b = mask & -mask
                blocked |= bans.get(b,0)
                mask -= b
            data.extend((blocked>>(64*i)) & MASK for i in range(len(limits)))
    return meta, limits, data


def compile_union(rows, valid, *, budget=2_000_000, wide=False, basis="differences"):
    """Count weighted unions of arbitrary core rows and 2-4 pair partitions.
    Input masks may have up to 320 bits. No trusted mass or shape arguments.
    Returns (histogram, arithmetic). Use Python for larger integers.
    """
    from .coverage import _validate_row
    from .pairs import _kind
    if basis not in ("differences","moments"):
        raise ValueError("unknown basis")
    if type(valid) is not int or valid < 0 or valid.bit_length() > 320:
        raise ValueError("expected up to 320 labels")
    if type(budget) is not int or budget <= 0:
        raise ValueError("expected positive budget")
    k, total = valid.bit_count(), 1
    pairs, normal, core = [], [], []
    for options in rows:
        row = dict(options)
        _validate_row(row,valid)
        q = sum(row.values())
        if q >= BASE:
            raise OverflowError("one row exceeds 64-bit input ABI")
        total *= q
        kind = _kind(row,valid)
        if kind is None:
            core.append(row)
        elif kind:
            pairs.append((q,kind))
        else:
            normal.append(q)
    if not 2 <= len(pairs) <= 4:
        raise ValueError("expected two to four pair partitions")
    if not core:
        core.append({0:1})
    if len(core)>64 or len(normal)>65536 or prod(map(len,core))>min(budget,2**28):
        raise BudgetError("native Cartesian core exceeds budget")
    a = _select(total,k+1,total,wide)
    core.sort(key=len)
    groups = _parts([es for q,es in pairs],min(budget,200_000))
    meta,limits,data = _pack(groups,core,basis=="moments")
    q = array("Q",[x for x,_ in pairs]+normal+[0])
    lib, _ = library()
    while True:
        out = array("Q",[0])*((k+1)*(a.bits//64))
        if lib.word_pairs(k,1<<len(pairs),len(limits),len(core),
                          *(x.buffer_info()[0] for x in (limits,meta,data,q,out)),a.bits):
            raise MemoryError
        hist = tuple(_Table(out,k+1))
        if sum(hist)==total:
            return hist,a
        if a.reason!="check":
            raise ArithmeticError("incorrect histogram mass")
        a = Arithmetic(128,"wide",total,total,True)
