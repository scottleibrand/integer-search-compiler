"""Unordered cardinality-constrained selection with sparse pair costs."""
from functools import lru_cache
from itertools import combinations
from math import comb
from . import integer


class SparseSelection:
    def __init__(self, slots, *, budget=1000000, cache_size=256):
        self.slots = integer(slots, 1)
        self.budget = integer(budget, 1)
        self._table = lru_cache(integer(cache_size))(self._component)

    @staticmethod
    def _component(rows, edges, k):
        best = {}
        costs = dict(edges)
        scores = dict(rows)
        for size in range(min(k,len(rows))+1):
            for ids in combinations(scores, size):
                value = sum(scores[i] for i in ids)
                for pair in combinations(ids,2):
                    cost = costs.get(pair, 0)
                    if cost is None:
                        break
                    value -= cost
                else:
                    if size not in best or value > best[size][0]:
                        best[size] = value, ids
        return best

    def maximum(self, scores, edges):
        """Return (utility, sorted IDs) or None. No ordering or prefix rules."""
        graph = {i:set() for i in scores}
        if any(type(i) is not str or type(v) is not int for i,v in scores.items()):
            raise ValueError('expected string IDs and integer scores')
        for (a,b),cost in edges.items():
            if a == b or b not in graph or a not in graph or b in graph[a]:
                raise ValueError('invalid pair')
            if cost is not None:
                integer(cost, 1, 2**63-1)
            graph[a].add(b)
            graph[b].add(a)
        left = set(graph)
        plans = []
        work = 0
        for root in sorted(graph):
            if root not in left:
                continue
            stack = [root]
            left.remove(root)
            members = []
            while stack:
                a = stack.pop()
                members.append(a)
                new = graph[a] & left
                left.difference_update(new)
                stack.extend(new)
            rows = tuple(sorted((i,scores[i]) for i in members))
            pairs = tuple(sorted(((a,b),edges.get((a,b),edges.get((b,a))))
                                 for a in members for b in graph[a] if a < b))
            for j in range(min(self.slots,len(rows))+1):
                work += comb(len(rows),j)
                if work > self.budget:
                    raise ValueError('component enumeration exceeds budget')
            plans.append((rows,pairs))
        before = self._table.cache_info().hits
        dp = {0:(0,())}
        for rows,pairs in plans:
            table = self._table(rows,pairs,self.slots)
            result = {}
            for n,(base,first) in dp.items():
                for size,(gain,ids) in table.items():
                    total = n+size
                    if total <= self.slots and (total not in result or base+gain > result[total][0]):
                        result[total] = base+gain, first+ids
            dp = result
        self.stats = dict(components=len(plans), reused=self._table.cache_info().hits-before, subsets=work)
        if self.slots in dp:
            value, ids = dp[self.slots]
            return value, tuple(sorted(ids))
