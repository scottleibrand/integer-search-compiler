"""Count labelled Boolean assignments without enumerating clause tables."""
from collections import Counter
from functools import cache


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def count(n, clauses):
    """Signed one-based literals. All n variables count, even unused ones."""
    if type(n) is not int or n < 0:
        raise ValueError("invalid variable count")
    rows = set()
    for clause in clauses:
        p = q = 0
        for x in clause:
            if type(x) is not int or not 1 <= abs(x) <= n:
                raise ValueError("invalid literal")
            if x > 0:
                p |= 1 << (x - 1)
            else:
                q |= 1 << (-x - 1)
        if not p & q:
            rows.add((p, q))

    def reduce_rows(rows, live, yes=0, no=0):
        while True:
            if yes & no:
                return 0
            live &= ~(yes | no)
            new = []
            positive = negative = used = 0
            for p, q in rows:
                if p & yes or q & no:
                    continue
                p &= live
                q &= live
                scope = p | q
                if not scope:
                    return 0
                if scope & (scope - 1):
                    used |= scope
                    new.append((p, q))
                else:
                    positive |= p
                    negative |= q
            if not (positive | negative):
                return solve(frozenset(new)) << (live ^ used).bit_count()
            rows, yes, no = new, positive, negative

    @cache
    def solve(rows):
        if not rows:
            return 1
        groups = []
        for p, q in rows:
            scope = p | q
            part = [(p, q)]
            for i in range(len(groups) - 1, -1, -1):
                mask, clauses = groups[i]
                if mask & scope:
                    scope |= mask
                    if len(part) < len(clauses):
                        part, clauses = clauses, part
                    part.extend(clauses)
                    groups.pop(i)
            groups.append((scope, part))
        if len(groups) > 1:
            result = 1
            for _, part in groups:
                result *= solve(frozenset(part))
                if not result:
                    break
            return result
        live = groups[0][0]
        freq = Counter(b for p, q in rows for b in bits(p | q))
        b = max(freq, key=lambda x: (freq[x], x))
        return reduce_rows(rows, live, yes=b) + reduce_rows(rows, live, no=b)

    try:
        return reduce_rows(rows, (1 << n) - 1)
    finally:
        solve.cache_clear()
