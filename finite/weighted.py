"""Exact counts of labelled nonnegative solutions to a weighted sum."""
from array import array
from math import gcd, lcm
from operator import index
import sys

from .frontend import BudgetError
from .sums import compile_sum


def _window(ws, n, native):
    width = sum(ws)
    bound = n.bit_length()*len(ws)
    if native and bound < 128 and n.bit_length() <= 64:
        from .word import _Table, library
        lib, _ = library()
        bits = 64 if bound < 64 else 128
        weights = array('i',ws)
        out = array('Q',[0])*(width*(bits//64))
        status = lib.word_weighted(n,len(ws),weights.buffer_info()[0],width,bits,
                                   out.buffer_info()[0])
        if status == 2:
            raise MemoryError
        if status:
            raise ArithmeticError("invalid weighted window")
        return _Table(out,width), bits
    row = [0]*(width-1)+[1]
    for bit in bin(n)[2:]:
        scratch = [0]*(2*width)
        scratch[::2] = row
        for weight in ws:
            for j in range(2*width-1,weight-1,-1):
                scratch[j] += scratch[j-weight]
        start = width-1+int(bit)
        row = scratch[start:start+width]
    return row, None


def weighted_counts(weights, targets, *, native=False, budget=2_000_000, report=None):
    """Count each requested target. Duplicate weights denote distinct variables.

    Use a small dense table, an existing periodic sum plan, or adjacent
    windows with a total work limit. Preserve duplicates and request order.
    """
    if type(native) is not bool or type(budget) is not int or budget < 1:
        raise ValueError("positive integer budget and boolean native required")
    ws, queries = tuple(map(index,weights)), list(map(index,targets))
    if any(w <= 0 for w in ws):
        raise ValueError("weights must be positive")
    top = max(queries, default=0)
    ws = tuple(w for w in ws if w<=top)
    if report is not None:
        report.clear()
        report.update(method='direct',windows=0)
    if not ws:
        return [int(n==0) for n in queries]
    scale = gcd(*ws)
    ws = tuple(w//scale for w in ws)
    qs = [n//scale if n>=0 and n%scale==0 else -1 for n in queries]
    if len(ws)==1:
        return [int(n>=0) for n in qs]
    requested = sorted({n for n in qs if n>0}, reverse=True)
    if not requested:
        return [int(n==0) for n in qs]
    top = requested[0]
    d, width = len(ws), sum(ws)
    if d>budget:
        raise BudgetError("too many weighted coordinates")
    dense = d*(top+1)
    # Greedily cover the remaining targets from the largest down.
    ends = []
    for n in requested:
        if not ends or ends[-1]-n>=width:
            ends.append(n)
    cost = 2*width*d*sum(n.bit_length() for n in ends)
    if dense<=min(cost,budget) and top<100_000:
        data = [1]+[0]*top
        for w in ws:
            for j in range(w,top+1):
                data[j]+=data[j-w]
        if report is not None:
            report.update(method='dense')
        return [data[n] if n>=0 else 0 for n in qs]
    # Adjacent requests can amortize a whole native row, even for
    # small periods. A sparse workload can still use the period cache.
    reuse = (native and len(requested)>=4*len(ends) and cost<=budget
             and d*top.bit_length()<128 and top.bit_length()<=64 and width<=1_000_000)
    if not reuse and d<=10 and top<sys.maxsize:
        period = lcm(*ws)
        cells = (d+1)*period
        if cells<=100_000 and d*cells<=min(budget,cost):
            try:
                plan = compile_sum([range(0,top+1,w) for w in ws],budget=budget)
            except BudgetError:
                pass
            else:
                if report is not None:
                    report.update(method=plan.method)
                return [plan.count_eq(n) for n in qs]
    if cost>budget or width>1_000_000:
        raise BudgetError("weighted window budget exceeded")
    values = {-1:0,0:1}
    widths = set()
    pos = 0
    for end in ends:
        row,bits = _window(ws,end,native)
        widths.add(str(bits or 'python'))
        while pos<len(requested) and end-requested[pos]<width:
            n = requested[pos]
            values[n] = row[width-1-(end-n)]
            pos += 1
    if report is not None:
        report.update(method='binary-windows',windows=len(ends),width=width,
                      arithmetic=sorted(widths),work=cost)
    return [values[n] for n in qs]
