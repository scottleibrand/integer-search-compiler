"""Recognize a common objective and compile per-query projections in one pass."""
from collections import Counter, defaultdict
from contextlib import ExitStack
import ctypes as C
from dataclasses import dataclass
from itertools import product
from math import prod
import os
from pathlib import Path

from .bitsets import decode
from .cache import load
from .codegen import Shape, COMBINE
from .compiled import prepare, shape_of
from .frontend import BudgetError
from .solve import Answer, flat
from .sparse import steps

root = Path(__file__).parent


def diff(xs, ys):
    # Multisets are essential when a score includes a repeated term.
    return tuple((Counter(xs)-Counter(ys)).elements())


@dataclass(frozen=True)
class Query:
    scores: tuple
    gates: tuple
    plus: tuple
    minus: tuple
    tests: tuple
    scope: tuple

    def choices(self, sizes, tables, start):
        # A projection fixes every input to all query-specific factors.
        # Fold deltas using Python integers even when their difference is wide.
        def read(i):
            f = tables[i]
            return f.values[flat(f.axes, digits, sizes)]
        for k, row in enumerate(product(*(range(sizes[i]) for i in self.scope))):
            digits = dict(zip(self.scope,row))
            if all(read(i) for i in self.tests):
                yield start+k, sum(map(read,self.plus))-sum(map(read,self.minus))


class Shared:
    def __init__(self, plans, workers, cache, force):
        first = plans[0]
        sizes = first.sizes
        budget = min(min(p.budget for p in plans), 2**31-1)
        n = first.candidates
        if n > budget or len(sizes)>64:
            raise BudgetError('shared grid exceeds dense budget')
        if not force and n>4096:
            # A single dense pass may already cost more than all sparse joins.
            costs = sum(sum(j for _,_,j in steps(shape_of(p),True)) for p in plans)
            if costs < n:
                raise BudgetError('prefer sparse elimination')

        ids, tables = {}, []
        def identify(f):
            key = f.axes, f.values
            if key not in ids:
                ids[key] = len(tables)
                tables.append(f)
            return ids[key]
        terms = [(tuple(map(identify,p.scores)),tuple(map(identify,p.gates))) for p in plans]
        # Choose a real score as the base. Prefer the most frequent objective,
        # then the shortest. Common gates can be applied during traversal.
        frequencies = Counter(s for s,_ in terms)
        base = min(frequencies,key=lambda s:(-frequencies[s],len(s)))
        gates = Counter(terms[0][1])
        for _,g in terms[1:]:
            gates &= Counter(g)
        gates = tuple(gates.elements())
        queries, bins = [], {}
        cells = visits = 0
        for scores,gs in terms:
            plus, minus, tests = diff(scores,base),diff(base,scores),diff(gs,gates)
            scope = tuple(sorted({a for i in plus+minus+tests for a in tables[i].axes}))
            width = prod(sizes[i] for i in scope)
            if scope not in bins:
                bins[scope] = cells
                cells += width
            visits += width
            queries.append(Query(scores,gs,plus,minus,tests,scope))
        if (len(bins)>256 or visits>budget or cells*(workers+1)*24 > 256<<20):
            raise BudgetError('projection budget exceeded')
        # Reserve for Python combination of projected outputs. Full-width
        # projections are especially costly even though they have one scope.
        if not force and n>1 and (n*len(bins)+min(128,n//4)*visits >= n*len(plans)
                                   or cells>=n):
            raise BudgetError('little projected reuse')

        def axes(indices):
            return tuple(tables[i].axes for i in indices)
        shape = Shape(sizes,axes(base),axes(gates))
        if len(shape.terms)>4096 or shape.words>=2**31:
            raise BudgetError('native source or layout limit exceeded')
        data,_,_ = prepare(n,tuple(tables[i].values for i in base),
                           tuple(tables[i].values for i in gates),shape.words,'dense')
        self.data = (C.c_int64*len(data)).from_buffer(data)
        self.choices = [tuple(q.choices(sizes,tables,bins[q.scope])) for q in queries]
        self.layout = (axes(range(len(tables))),base,gates)
        self.inputs = [(p.scores,p.gates) for p in plans]
        self.tables = tuple(tables)
        self.offsets = bins
        self.queries = queries
        self.domains = [p.domains for p in plans]
        cut = shape.prefix(64)
        self.cut = cut
        prefix = prod(sizes[:cut])
        header = (f'constexpr uint bin_count={cells}u, prefix_count={prefix}u;\n'
                  + shape.block(cut,False,bins))
        lib, info = load((root/'batch.cpp').resolve(),
                         {'scatter.hpp':header,'combine.hpp':COMBINE},True,'',cache)
        self.run = lib.run_batch
        ptr = C.POINTER(C.c_int64)
        self.run.argtypes = [ptr,C.c_uint,C.c_uint,ptr]
        self.run.restype = C.c_int
        self.cells = cells
        self.workers = workers
        self.stats = dict(method='shared',candidates=n,queries=len(queries),bins=cells,
                          scopes=tuple(bins),cache=info['status'])

    def solve(self, mode):
        out = (C.c_int64*(3*self.cells))()
        if self.run(self.data,mode,self.workers,out):
            raise RuntimeError('shared traversal failed')
        results = []
        for domains,choices in zip(self.domains,self.choices):
            value,ways,rank = None,0,None
            for i,delta in choices:
                v,w,r = out[3*i],out[3*i+1],out[3*i+2]
                if not w:
                    continue
                if mode:
                    v += delta
                if not ways or (v>value if mode==2 else v<value):
                    value,ways,rank = v,w,r
                elif v==value:
                    ways += w
                    rank = min(rank,r)
            results.append(Answer(value,ways,decode(domains,rank) if ways else None))
        return results


class Batch:
    """Snapshot collection. Distinct domain shapes can share one caller interface."""
    def __init__(self, plans, *, workers, cache, method):
        self.plans = tuple(plans)
        if method not in ('auto','shared','separate'):
            raise ValueError('expected auto, shared or separate')
        if workers is None:
            workers = int(os.getenv('ISC_WORKERS', min(os.cpu_count() or 1,10)))
        if type(workers) is not int or not 1<=workers<=64:
            raise ValueError('expected 1 to 64 workers')
        self.workers,self.cache = workers,cache
        groups = defaultdict(list)
        for i,p in enumerate(self.plans):
            groups[p.sizes,bool(p.limits)].append(i)
        self.groups,self.stats = [],[]
        for (_,limits),indices in groups.items():
            part = None
            reason = 'requested independent solves'
            if method=='shared' and limits:
                raise ValueError('additive limits use the packed solver')
            if limits or (len(indices)==1 and method=='auto'):
                reason = 'packed limits' if limits else 'single search'
            elif method!='separate':
                try:
                    part = Shared([self.plans[i] for i in indices],workers,cache,method=='shared')
                except (BudgetError,OverflowError) as exc:
                    if method=='shared':
                        raise
                    reason = str(exc)
            self.groups.append((indices,part))
            self.stats.append(part.stats if part else dict(method='separate',queries=len(indices),
                                                          reason=reason))

    def _solve(self,mode):
        results = [None]*len(self.plans)
        with ExitStack() as stack:
            sessions = {}
            for indices,part in self.groups:
                if part:
                    for i,ans in zip(indices,part.solve(mode),strict=True):
                        results[i] = ans
                    continue
                for i in indices:
                    p = self.plans[i]
                    if p.limits:
                        results[i] = p._solve(p.scores if mode else (),mode==2)
                        continue
                    key = shape_of(p),p.budget
                    if key in sessions:
                        session = sessions[key].bind(p)
                    else:
                        session = stack.enter_context(p.native(device='cpu',workers=self.workers,cache=self.cache))
                        sessions[key] = session
                    results[i] = session._solve(mode)
        return tuple(results)

    def minimum(self):
        return self._solve(1)

    def maximum(self):
        return self._solve(2)

    def count(self):
        return tuple(x.count for x in self._solve(0))

    def first(self):
        return tuple(x.witness for x in self._solve(0))

    def certificates(self, *, scoring=True):
        """Check shared splits and individually check any separate fallback."""
        if all(part for _,part in self.groups) and self.groups:
            yield self.certificate()
            return
        for indices,part in self.groups:
            if part:
                yield self._shared_file([part])
            elif self.plans[indices[0]].limits:
                for i in indices:
                    yield self.plans[i].certificate(scoring=scoring)
            else:
                from .proofs import bundle_native
                yield from bundle_native(self._individual(indices,scoring))

    def _individual(self, indices, scoring):
        for i in indices:
            plan = self.plans[i]
            with plan.native(device='cpu',workers=self.workers,cache=self.cache) as session:
                proof = session.certificate(scoring=scoring)
            yield proof

    def certificate(self):
        """Return a standalone Lean file checking every shared structural split."""
        if not self.groups or any(part is None for _,part in self.groups):
            raise ValueError('a batch certificate requires shared plans throughout')
        return self._shared_file([part for _,part in self.groups])

    @staticmethod
    def _shared_file(parts):
        from .proofs import source,grid
        code = [source('Batch','Grid','Scatter'),'open Batch']
        for j,part in enumerate(parts):
            sizes = tuple(map(len,part.domains[0]))
            code.append(grid(sizes,len(sizes)-part.cut,63,f'grid{j}'))
            axes,scores,gates = part.layout
            code.append(f'def layout{j} : Layout := ⟨{list(map(list,axes))}, {list(scores)}, {list(gates)}⟩')
            code.append(f'def dims{j} : List Nat := {list(sizes)}')
            regions = [(list(s),n) for s,n in part.offsets.items()]
            code.append(f'def regions{j} : List Scatter.Region := {regions}')
            code.append(f'theorem spaces{j} : Scatter.allocated dims{j} {part.cells} regions{j} '
                        '= true := by decide +kernel')
            # The certificate uses the unmodified term data and the exact
            # filtered offsets and deltas consumed by solve(), including holes.
            for i,table in enumerate(part.tables):
                code.append(f'def cell{j}_{i} : List Int := {list(map(int,table.values))}')
            names = ', '.join(f'cell{j}_{i}' for i in range(len(part.tables)))
            code.append(f'def values{j} : List (List Int) := [{names}]')
            code.append(f'def data{j} : Tables := Scatter.tables dims{j} layout{j} values{j}')
            code.append(f'def term{j} (i : Nat) := (axesOf layout{j} i, values{j}[i]?.getD [])')
            # Re-read the input factors independently of the planner's IDs.
            # Share large literals by their entire value tuple, never by a hash alone.
            literals = {f.values:f'cell{j}_{i}' for i,f in enumerate(part.tables)}
            def original(fs):
                cells = []
                for f in fs:
                    name = literals.get(f.values)
                    if name is None:
                        name = str(list(map(int,f.values)))
                    cells.append(f'({list(f.axes)}, {name})')
                return '['+', '.join(cells)+']'
            for k,q in enumerate(part.queries):
                fields = (q.scores,q.gates,q.plus,q.minus,q.tests,q.scope)
                args = ', '.join(str(list(f)) for f in fields)
                code.append(f'def query{j}_{k} : Query := ⟨{args}⟩')
                scores0, gates0 = part.inputs[k]
                code.append(f'theorem source{j}_{k} : '
                            f'(query{j}_{k}.scores.map term{j}, query{j}_{k}.gates.map term{j}) = '
                            f'({original(scores0)}, {original(gates0)}) := by rfl')
                code.append(f'theorem split{j}_{k} : accepts layout{j} query{j}_{k} = true := by decide +kernel')
                base = part.offsets[q.scope]
                code.append(f'theorem allocated{j}_{k} : (query{j}_{k}.scope, {base}) ∈ regions{j} '
                            ':= by decide +kernel')
                choices = [(i,int(d)) for i,d in part.choices[k]]
                code.append(f'def edits{j}_{k} : Scatter.Choices := {choices}')
                code.append(f'theorem checkEdits{j}_{k} : Scatter.corrections dims{j} layout{j} '
                            f'query{j}_{k} data{j} {base} = edits{j}_{k} := by decide +kernel')
        return '\n'.join(code)+'\n'
