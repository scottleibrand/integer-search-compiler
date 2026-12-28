"""Share exact rank counts and first crossings, retaining the scalar planner."""
from array import array
from math import comb
from operator import index

from .sums import count_box_le


def _independent(m, n, k, allowed, budget, native):
    if allowed is None:
        return count_box_le(m, n, k, budget=budget, native=native)
    lo, hi = 0, k+1
    while lo < hi:
        mid = (lo+hi)//2
        if count_box_le(m, n, mid, budget=budget, native=native) > allowed:
            hi = mid
        else:
            lo = mid+1
    return lo


def _run(m, width, last, tasks, out):
    from .word import library, MASK
    if len(tasks) >= 2**31 or comb(m+width, m) >= 2**128:
        return False
    lib, _ = library()
    queries = array('Q')
    for _, n, k, allowed in tasks:
        # No row entry exceeds the checked mass. A still larger budget
        # cannot have a hit. Larger n has no effect above the score limit.
        cap = min(allowed, 2**128-1) if allowed is not None else 0
        queries.extend((min(n,last), k, allowed is not None, cap & MASK, cap >> 64))
    result = array('Q',[0])*(2*len(tasks))
    status = lib.word_ranks(m, width, last, len(tasks), queries.buffer_info()[0],
                            result.buffer_info()[0])
    if status == 2:
        raise MemoryError
    if status:
        raise ArithmeticError("inconsistent shared rank plan")
    for j, (i, *_) in enumerate(tasks):
        out[i] = result[2*j] + (result[2*j+1] << 64)
    return True


def rank_batch(queries, *, budget=2_000_000, native=False, report=None):
    """Evaluate (m,n,k) counts or (m,n,stop,allowed) first strict crossings.

    A crossing is the least nonnegative score below stop with count > allowed,
    or stop if there is no hit. native=True shares eligible prefixes. The CPU
    kernel has differential tests and uses the identities proved in the SDK.
    """
    if type(native) is not bool:
        raise ValueError("expected native=False or True")
    if type(budget) is not int or budget < 1:
        raise ValueError("invalid cell budget")
    rows, groups = [], {}
    for query in queries:
        q = tuple(map(index,query))
        if len(q) not in (3,4):
            raise ValueError("expected a rank count or crossing")
        m,n = sorted(q[:2])
        if m < 0:
            raise ValueError("negative box dimension")
        allowed = q[3] if len(q)==4 else None
        k = q[2] if allowed is None else q[2]-1
        if allowed is not None and k < -1:
            raise ValueError("negative stop")
        if (native and (allowed is None or allowed >= 0)
                and 3 <= m <= 128 and max(17,m) <= k < 100_000
                and m*(k+1) <= budget and 2*k <= m*n):
            # RankSDK.correction permits exactly the single negative shifts.
            cap = None if k <= 2*n+2 else n
            groups.setdefault((m,cap), []).append((len(rows),n,k,allowed))
        rows.append((m,n,k,allowed))
    out = [None]*len(rows)
    builds = users = corrections = 0
    for (m,cap), tasks in groups.items():
        if len(tasks)<2:
            continue
        last = max(k for _,_,k,_ in tasks)
        if _run(m, last if cap is None else cap, last, tasks, out):
            builds += 1
            users += len(tasks)
            if cap is None:
                corrections += sum(k>n for _,n,k,_ in tasks)
    for i, args in enumerate(rows):
        if out[i] is None:
            out[i] = _independent(*args, budget, native)
    if report is not None:
        report.clear()
        report.update(builds=builds, users=users, corrections=corrections,
                      independent=len(rows)-users)
    return out
