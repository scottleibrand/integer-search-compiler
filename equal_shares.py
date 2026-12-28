"""Exact cost-proportional Method of Equal Shares for approval profiles."""
from functools import lru_cache
from collections import Counter
from fractions import Fraction

from parametric import Path, partition


class EqualShares:
    """Positive integer costs. Each supporter list contains distinct voter indices.

    Use lower cost then more votes. Remaining ties require an explicit order.
    """
    def __init__(self, voters, costs, supporters, *, order=None, sparse=None):
        if type(voters) is not int or voters <= 0 or set(costs) != set(supporters):
            raise ValueError('invalid profile')
        self.n = voters
        self.cost = dict(costs)
        if any(type(c) is not int or c <= 0 for c in costs.values()):
            raise ValueError('expected positive integer costs')
        # Long packed masks are expensive once many histories diverge.
        self.sparse = voters >= 8192 if sparse is None else sparse
        self.full = voters if self.sparse else (1 << voters)-1
        self.masks = {}
        for c, ids in supporters.items():
            if self.sparse:
                ids = tuple(ids)
                if len(set(ids)) != len(ids) or any(type(i) is not int or not 0 <= i < voters for i in ids):
                    raise ValueError('invalid or repeated voter')
                self.masks[c] = ids
                continue
            bits = bytearray((voters+7)//8)
            for i in ids:
                if type(i) is not int or not 0 <= i < voters or bits[i//8] & (1<<(i%8)):
                    raise ValueError('invalid or repeated voter')
                bits[i//8] |= 1<<(i%8)
            self.masks[c] = int.from_bytes(bits, 'little')
        if order is not None:
            order = list(order)
            if set(order) != set(costs) or len(order) != len(costs):
                raise ValueError('invalid final priority')
        self.explicit = order is not None
        self.count = {c: len(mask) if self.sparse else mask.bit_count() for c, mask in self.masks.items()}
        self.priority = {c: (costs[c], -self.count[c], i)
                         for i,c in enumerate(order if order is not None else costs)}
        self.projects = sorted((c for c in costs if self.count[c]),
                               key=lambda c: (-self.count[c], self.priority[c]))

    def _run(self, path):
        # Each mask holds voters with the same balance (a*B+b)/scale.
        x = path.x
        groups = [(self.full, 1, 0)]
        sparse = self.sparse
        if sparse:
            group_id = [0]*self.n
        scale = self.n
        todo = self.projects.copy()
        winners = []
        prior = {}
        while todo:
            if not sparse:
                ordered = sorted((a*x+b, i, mask, a, b) for i,(mask,a,b) in enumerate(groups))
            bounds = {}
            best = None
            tied = False
            for c in todo:
                support = self.masks[c]
                cost = self.cost[c]
                rich = self.count[c]
                if c in prior:
                    a,b,d = prior[c]
                    if d == 0 or (best is not None and (a*x+b)*best_den > best_num*d):
                        # All balances only fall. A lower price bound from
                        # an earlier round is valid at the current one.
                        bounds[c] = prior[c]
                        continue
                if best is not None and rich*best_num < best_den:
                    # Nobody can have effective support larger than the raw count.
                    bounds[c] = (0, cost*scale, rich*cost)
                    continue
                # An arbitrary subset pays at most its available balances.
                # For every other supporter use the cap. This gives a lower
                # bound on the required price even if the subset later changes.
                ra, rb = 0, cost*scale
                if sparse:
                    freq = Counter(group_id[j] for j in support)
                    ordered = sorted((a*x+b, i, k, a, b) for i,k in freq.items()
                                     for _,a,b in (groups[i],))
                for money, i, mask, a, b in ordered:
                    k = mask if sparse else (mask & support).bit_count()
                    if k == 0:
                        continue
                    if money*rich >= ra*x+rb:
                        break
                    rich -= k
                    ra -= k*a
                    rb -= k*b
                den = rich*cost
                bounds[c] = (ra, rb, den)
                if rich == 0:
                    continue
                num = ra*x+rb
                delta = 1 if best is None else best_num*den-num*best_den
                if delta > 0 or (delta == 0 and self.priority[c] < self.priority[best]):
                    tied = (delta == 0 and self.priority[c][:2] == self.priority[best][:2])
                    best, best_num, best_den = c, num, den
                elif delta == 0 and self.priority[c][:2] == self.priority[best][:2]:
                    tied = True

            if best is None:
                for a,b,_ in bounds.values():
                    path.require(a,b,True)
                break
            if tied and not self.explicit:
                raise ValueError('unresolved tie, supply final order')
            ra, rb, den = bounds[best]
            rich = den//self.cost[best]
            path.require(ra,rb,True)
            for c,(a,b,d) in bounds.items():
                if c != best:
                    # A zero denominator means the witness is unaffordability.
                    strict = (d == 0 or self.priority[c] < self.priority[best] or
                              (not self.explicit and self.priority[c][:2] == self.priority[best][:2]))
                    path.require(a*den-ra*d, b*den-rb*d, strict)

            # The winning subset must be tight. Charge the cap to all who
            # can afford it and remove depleted voters from positive groups.
            new = {}
            if sparse:
                freq = Counter(group_id[j] for j in self.masks[best])
                paid, kept = {}, {}
            for i,(mask,a,b) in enumerate(groups):
                hit = freq[i] if sparse else mask & self.masks[best]
                if mask != hit:
                    key = (a*rich,b*rich)
                    # Packed groups are disjoint, so addition merges them
                    # just as it adds cardinalities on the sparse route.
                    new[key] = new.get(key,0) + (mask-hit)
                    if sparse:
                        kept[i] = key
                if hit:
                    u,v = a*rich-ra, b*rich-rb
                    if u*x+v >= 0:
                        path.require(u,v)
                        key = (u,v)
                    else:
                        path.require(-u,-v)
                        key = (0,0)
                    new[key] = new.get(key,0)+hit
                    if sparse:
                        paid[i] = key
            if sparse:
                index = {key:i for i,key in enumerate(new)}
                untouched = [index[kept[i]] if i in kept else -1 for i in range(len(groups))]
                next_id = [untouched[i] for i in group_id]
                for j in self.masks[best]:
                    next_id[j] = index[paid[group_id[j]]]
                group_id = next_id
            groups = [(mask,a,b) for (a,b),mask in new.items()]
            scale *= rich
            todo.remove(best)
            if sparse:
                # Carry the same inequalities through the scale change.
                prior = {c: (a*rich,b*rich,d) for c,(a,b,d) in bounds.items() if c != best}
                todo.sort(key=lambda c: Fraction(prior[c][2],prior[c][0]*x+prior[c][1]),
                          reverse=True)
            winners.append(best)
        return tuple(winners)

    def fixed(self, budget):
        if type(budget) is not int or budget < 0:
            raise ValueError('nonnegative integer budget required')
        return self._run(Path(budget,budget))

    def paths(self, start, stop, *, record=False):
        if start < 0:
            raise ValueError('negative budget')
        return partition(self._run,start,stop,record=record)

    def _limits(self, chosen):
        cost = sum(self.cost[c] for c in chosen)
        left = self.cost.keys()-set(chosen)
        return cost, cost + min((self.cost[c] for c in left), default=sum(self.cost.values())+1)

    def completed(self, start, stop):
        """Default Add1, integral steps and exhaustive stop. Inclusive output runs."""
        if len(self.projects) != len(self.cost):
            raise ValueError('Add1 requires support for every project')
        if not 0 <= start <= stop <= sum(self.cost.values())+1:
            raise ValueError('range exceeds total cost')
        n = self.n

        @lru_cache(maxsize=None)
        def grid(k):
            w = self.fixed(k*n)
            return w, *self._limits(w)

        last = None
        for seg in self.paths(start, stop):
            lo = seg.lo
            while lo <= seg.hi:
                k = lo//n
                hi = min(seg.hi, (k+1)*n-1)
                w = seg.output
                _, exhausted = self._limits(w)
                while exhausted <= lo:
                    k += 1
                    trial, cost, exhaust = grid(k)
                    if cost > lo:
                        hi = min(hi,cost-1)
                        break
                    w, exhausted = trial, exhaust
                else:
                    hi = min(hi,exhausted-1)
                if last and last[2] == w:
                    last = (last[0],hi,w)
                else:
                    if last:
                        yield last
                    last = (lo,hi,w)
                lo = hi+1
        if last:
            yield last
