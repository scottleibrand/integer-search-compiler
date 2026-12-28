"""Compile finite integer searches. See README.md for the supported Python subset."""
from math import prod
from operator import index
from views import Factored
from .frontend import Extract, Limit, BudgetError, body
from .solve import eliminate, Answer
from .bitsets import rows, decode, optimize
from .sums import compile_sum, count_box_le, count_progressions
from .rank_queries import rank_batch
from .weighted import weighted_counts


class Search:
    """A snapshot of the input domains, score terms and constraints."""
    def __init__(self, domains, *, score=None, where=None, budget=2_000_000, backend='auto', merge=True,
                 score_table=None):
        if backend not in ('auto', 'python', 'numpy'):
            raise ValueError('unknown arithmetic backend')
        if type(budget) is not int or budget < 1:
            raise ValueError('invalid cell budget')
        # Normalize NumPy integer coordinates before arithmetic on them.
        self.domains = tuple(tuple(v if isinstance(v, Factored) else index(v)
                                   for v in d) for d in domains)
        if any(not d for d in self.domains):
            raise ValueError('each domain must be nonempty')
        self.budget = budget
        self.backend = backend
        self.merge = merge
        self.sizes = tuple(map(len, self.domains))
        self.candidates = prod(self.sizes)
        if score_table is not None and (score is None or type(score_table) is not dict):
            raise ValueError('score_table requires a dictionary and a score function')
        parse = Extract(self.domains, budget, score_table)
        self.scores = tuple(parse.terms(*body(score))) if score is not None else ()
        self._keys = tuple(parse.keys) if score_table is not None else None
        parse.score_table = None
        predicates = tuple(parse.predicates(*body(where))) if where is not None else ()
        self.gates = tuple(f for f in predicates if not isinstance(f, Limit))
        self.limits = tuple(f for f in predicates if isinstance(f, Limit))
        self.terms = self.scores + self.gates + tuple(f for r in self.limits for f in r.terms)
        self._masks = None
        self.stats = {}

    def explain(self):
        return dict(candidates=self.candidates, terms=len(self.terms),
                    retained_cells=sum(len(f.values) for f in self.terms),
                    axes=[f.axes for f in self.terms],
                    representations=sorted({f.representation for f in self.terms}), **self.stats)

    def _solve(self, scores, maximum=False):
        if self.limits:
            masks, width = self._bits()
            answer, stats = optimize(self.domains, self.sizes, scores, masks, width,
                                     self.stats['split'], maximum, self.budget)
            self.stats = {**self.stats, **stats}
            return answer
        answer, self.stats = eliminate(self.domains, scores, self.gates, maximum, self.budget, self.backend, self.merge)
        return answer

    def certificate(self, *, scoring=True):
        """Standalone Lean plan checks for this Python snapshot."""
        from .proofs import python_certificate
        return python_certificate(self, bool(scoring))

    def with_scores(self, changes):
        """Return a new snapshot with dictionary edits, leaving this plan intact."""
        from copy import copy
        from .frontend import Factor
        if self._keys is None or type(changes) is not dict:
            raise ValueError('declare score_table and pass a dictionary of changes')
        edits = {key:index(value) for key,value in changes.items()}
        missing = set(edits)
        scores = []
        for f,keys in zip(self.scores,self._keys,strict=True):
            touched = edits.keys() & keys
            missing.difference_update(touched)
            if touched:
                values = tuple(edits.get(k,v) for k,v in zip(keys,f.values,strict=True))
                f = Factor(f.axes, values, f.representation)
            scores.append(f)
        if missing:
            raise KeyError(next(iter(missing)))
        other = copy(self)
        other.scores = tuple(scores)
        other.terms = other.scores + self.terms[len(scores):]
        other._masks, other.stats = None, {}
        return other

    def native(self, *, device='auto', workers=None, cache=True, method='auto'):
        """Compile a sparse or dense C++20 search, optionally using Metal for dense loops."""
        from .compiled import Native
        return Native(self, device=device, workers=workers, cache=cache, method=method)

    def minimum(self):
        return self._solve(self.scores)

    def maximum(self):
        return self._solve(self.scores, True)

    def _sum_count(self):
        if len(self.limits) == 1 and not self.gates and self._masks is None:
            answer = count_progressions(self.limits[0], self.sizes, self.budget)
            if answer is not None:
                count, period = answer
                self.stats = dict(method="periodic-sum" if period else "prefix-sum", period=period)
                return count
        return None

    def count(self):
        count = self._sum_count()
        if count is not None:
            return count
        if self.limits:
            return sum(mask.bit_count() for mask in self._bits()[0])
        return self._solve(()).count

    def range_counts(self, *, levels=None, weights=None, width=8192, cache=True):
        """Count by maximum level and additive weight with native threshold masks."""
        from .ranges import counts
        return counts(self, levels=levels, weights=weights, width=width, cache=cache)

    def exists(self):
        count = self._sum_count()
        if count is not None:
            return count != 0
        if self.limits:
            return any(self._bits()[0])
        return self._solve(()).count != 0

    def first(self):
        """One witness, in elimination tie order unless using the ordered split."""
        if self.limits:
            return next(self.matches(), None)
        return self._solve(()).witness

    def _bits(self):
        if self._masks is None:
            self._masks = rows(self.sizes, self.gates, self.limits, self.budget)
        masks, width, self.stats = self._masks
        return masks, width

    def matches(self):
        """Enumerate survivors in product order if the packed output fits."""
        masks, width = self._bits()
        for i, mask in enumerate(masks):
            while mask:
                bit = mask & -mask
                yield decode(self.domains, i*width + bit.bit_length()-1)
                mask -= bit


compile_search = Search


def compile_batch(plans, *, workers=None, cache=True, method='auto'):
    """Group compatible search snapshots and compile shared CPU traversals."""
    from .batch import Batch
    return Batch(plans, workers=workers, cache=cache, method=method)
