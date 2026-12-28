"""Compile a bounded ordered selection to the native v1 kernel. See selection/README.md."""
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import combinations
from . import _native


def integer(x, lo=0, hi=2**31-1):
    if type(x) is not int or not lo <= x <= hi:
        raise ValueError(f'expected integer in [{lo}, {hi}]')
    return x


@dataclass(frozen=True)
class Item:
    id: str
    score: int
    group: str | None = None
    preferred: bool = False
    protected: bool = False


@dataclass(frozen=True)
class Answer:
    witness: tuple | None
    value: tuple | None
    bound: tuple | None
    complete: bool
    nodes: int
    violations: tuple = ()


class Selection:
    """IDs are stable across edits. Ties prefer earlier input positions."""
    def __init__(self, items, slots, *, weights=None, quotas=None, edges=None,
                 hard_spacing=False, hard_quotas=False, pinned=()):
        self._slots = integer(slots, 1, 32)
        self._weights = tuple(range(slots, 0, -1) if weights is None else weights)
        if len(self.weights) != slots or sorted(map(integer, self.weights), reverse=True) != list(self.weights):
            raise ValueError('supply one nonincreasing nonnegative weight per position')
        if type(hard_spacing) is not bool or type(hard_quotas) is not bool:
            raise ValueError('hard modes must be Boolean')
        self._flags = int(hard_spacing) + 2*int(hard_quotas)
        self._certificate = None
        self._items = {}
        self._warm = ()
        self._pinned = ()
        self._edges = {}
        self.add(items)
        self.freeze(pinned)
        self.set_quotas(quotas or {})
        self.set_edges(edges or {})

    @property
    def slots(self):
        return self._slots

    @property
    def weights(self):
        return self._weights

    @property
    def flags(self):
        return self._flags

    def set_quotas(self, quotas):
        targets = [0]*self.slots
        for position, minimum in quotas.items():
            targets[integer(position, 1, self.slots)-1] = integer(minimum, 0, position)
        self._targets = targets

    def set_edges(self, edges):
        """None means forbidden, positive integers are utility penalties."""
        pairs = {}
        for (a,b), cost in edges.items():
            if a == b or a not in self._items or b not in self._items or (b,a) in pairs:
                raise ValueError('require a unique pair of distinct existing IDs')
            pairs[a,b] = None if cost is None else integer(cost, 1, 2**63-1)
        self._edges = pairs

    def add(self, items):
        rows = self._items.copy()
        for r in items:
            if not isinstance(r.id, str) or r.id in rows or (r.group is not None and not isinstance(r.group, str)):
                raise ValueError('expected unique string IDs and optional string group')
            integer(r.score, -2**63, 2**63-1)
            if type(r.preferred) is not bool or type(r.protected) is not bool:
                raise ValueError('expected Boolean flags')
            rows[r.id] = r
        integer(len(rows), 0, 128)
        self._items = rows

    def remove(self, key):
        if key in self._pinned:
            raise ValueError('unfreeze first')
        del self._items[key]
        self._edges = {e:c for e,c in self._edges.items() if key not in e}

    def update_scores(self, changes):
        self._items.update({i: replace(self._items[i], score=integer(v, -2**63, 2**63-1))
                            for i,v in changes.items()})

    def freeze(self, ids):
        ids = tuple(ids)
        if len(ids) > self.slots or len(set(ids)) != len(ids) or not set(ids) <= self._items.keys():
            raise ValueError('invalid prefix')
        self._pinned = ids

    def propose(self, ids):
        """Supply an existing valid ordering as a floor, even on early stop."""
        ids = tuple(ids)
        if self.evaluate(ids) is None:
            raise ValueError('infeasible proposal')
        self._warm = ids

    def evaluate(self, ids):
        """Independent Python evaluator. Return None for an infeasible witness."""
        ids = tuple(ids)
        if (len(ids) != self.slots or len(set(ids)) != self.slots or
                ids[:len(self._pinned)] != self._pinned or not set(ids) <= self._items.keys()):
            return None
        protected = repeats = missing = preferred = value = 0
        previous = None
        violations = []
        for p, (i, w, quota) in enumerate(zip(ids, self.weights, self._targets), 1):
            row = self._items[i]
            protected += row.protected
            preferred += row.preferred
            value += row.score*w
            if row.group is not None and previous == row.group:
                repeats += 1
                violations.append(('repeat', p, previous))
            if preferred < quota:
                missing += quota-preferred
                violations.append(('shortfall', p, quota-preferred))
            previous = row.group
        if (self.flags & 1 and repeats) or (self.flags & 2 and missing):
            return None
        for a,b in combinations(ids, 2):
            cost = self._edges.get((a,b), self._edges.get((b,a), 0))
            if cost is None:
                return None
            value -= cost
        return (protected, -repeats, -missing, value), tuple(violations)

    def maximum(self, *, nodes=2_000_000, cancel=None, exclude=(), incremental=True):
        """Always check complete. None with complete=False means unknown."""
        integer(nodes, 1, 2**64-1)
        ids = tuple(self._items)
        if len(ids) < self.slots:
            return Answer(None, None, None, True, 0)
        # A previous optimum still wins if only unused rows lost utility.
        # Re-check policy, item identities and input order (including tie order).
        signature = (self.slots, self.weights, self.flags, tuple(self._targets),
                     tuple(self._edges.items()), self._pinned)
        if incremental and not exclude and self._certificate:
            policy, previous, winner = self._certificate
            if (policy == signature and ids == tuple(previous) and all(
                    row == previous[i] or
                    (i not in winner.witness and row.score <= previous[i].score and
                     replace(row, score=previous[i].score) == previous[i])
                    for i,row in self._items.items())):
                return replace(winner, nodes=0)
        index = {x:i for i,x in enumerate(ids)}
        groups = {None:-1}
        rows = [_native.Row(r.score, groups.setdefault(r.group, len(groups)), r.preferred, r.protected)
                for r in self._items.values()]
        pairs = [_native.Edge(index[a],index[b],-1 if c is None else c) for (a,b),c in self._edges.items()]
        def encode(seq):
            return tuple(index[x] for x in seq)
        exclude = tuple(exclude)
        if exclude and len(exclude) != self.slots:
            raise ValueError('exclude must be a complete witness')
        warm = ()
        if self._warm and incremental:
            # Retain surviving order, repair removals and new pins. The kernel
            # validates this proposal against all current constraints.
            warm = tuple(dict.fromkeys((*self._pinned, *(i for i in self._warm if i in index), *ids)))[:self.slots]
        result, path = _native.solve(rows, self.weights, self._targets, self.flags, pairs,
                                     encode(self._pinned), encode(warm), encode(exclude), nodes, cancel)
        bound = result.bound.key()
        if not result.found:
            return Answer(None, None, None if result.complete else bound, bool(result.complete), result.nodes)
        witness = tuple(ids[i] for i in path)
        check = self.evaluate(witness)
        if check is None or check[0] != result.value.key() or witness == tuple(exclude) or check[0] > bound:
            raise ArithmeticError('native witness rejected')
        if not exclude:
            self._warm = witness
        answer = Answer(witness, check[0], bound, bool(result.complete), result.nodes, check[1])
        if result.complete and not exclude:
            self._certificate = signature, self._items.copy(), answer
        return answer


def compile_selection(items, slots, **policy):
    return Selection(items, slots, **policy)


@dataclass(frozen=True)
class Precision:
    answer: Answer
    scale: int
    error: Fraction
    certified: bool
    exact_utility: Fraction | None


def fixed_point(items, slots, *, scales=(1000, 1000000, 1000000000), nodes=2000000, **policy):
    """Refine ambiguous scores. Integer pair costs are in ORIGINAL utility units."""
    items = tuple(items)
    scores = {r.id:Fraction(r.score) for r in items}
    edges = policy.pop('edges', {})
    last = None
    for scale in scales:
        integer(scale, 1, 2**63-1)
        rows = [replace(r, score=round(scores[r.id]*scale)) for r in items]
        scaled = {e:None if c is None else integer(c, 1, 2**63-1)*scale for e,c in edges.items()}
        plan = Selection(rows, slots, edges=scaled, **policy)
        answer = plan.maximum(nodes=nodes)
        error = max((abs(scores[r.id]-Fraction(r.score,scale)) for r in rows), default=Fraction()) * sum(plan.weights)
        exact = None
        safe = answer.complete
        if answer.witness:
            rounded = {r.id:r.score for r in rows}
            exact = Fraction(answer.value[-1],scale) + sum(
                (scores[i]-Fraction(rounded[i],scale))*w for i,w in zip(answer.witness,plan.weights))
            if error and safe:
                other = plan.maximum(nodes=nodes, exclude=answer.witness)
                safe = (other.bound is None or other.bound[:3] < answer.value[:3] or
                        (other.bound[:3] == answer.value[:3] and Fraction(other.bound[-1],scale)+error < exact))
        last = Precision(answer, scale, error, safe, exact)
        if safe:
            return last
    if last is None:
        raise ValueError('supply at least one scale')
    return last
