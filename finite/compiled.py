"""Explicit native compilation of local-factor plans."""
import ctypes as C
from array import array
from operator import index
from pathlib import Path
from statistics import median
from threading import Lock
from time import perf_counter_ns
import os
import sys
import weakref

from .cache import load
from . import sparse
from .bitsets import decode
from .codegen import Shape, COMBINE
from .frontend import BudgetError
from .solve import Answer


def shape_of(plan):
    if plan.limits:
        raise ValueError('use the packed solver for additive limits')
    shape = Shape(plan.sizes, tuple(f.axes for f in plan.scores), tuple(f.axes for f in plan.gates))
    if (len(shape.sizes)>512 or len(shape.terms)>4096 or
            len(shape.sizes)+2*sum(shape.sizes)>=2**31 or shape.words>=2**31):
        raise BudgetError('native source or layout limit exceeded')
    return shape


def prepare(candidates, scores, gates, words, method):
    peaks = tuple(max(map(abs, values)) for values in scores)
    bound = sum(peaks)
    if (method=='dense' and candidates >= 2**63) or bound >= 2**63:
        raise OverflowError('native costs or original counts may exceed int64')
    buf = array('q')
    for values in scores+gates:
        buf.extend(values)
    if len(buf)!=words:
        raise ValueError('incorrect native table length')
    if not buf:
        buf.append(0)
    return buf, peaks, candidates < 2**32 and bound < 2**31


def library(shape, cpu_only, cache, method):
    if method=='sparse':
        src, metal, cpu_only = 'sparse.cpp', '', True
        headers = {'objective.hpp':sparse.emit(shape)}
    else:
        src = 'runner.mm'
        cpu, metal = shape.emit()
        headers = {'objective.hpp':cpu, 'combine.hpp':COMBINE}
    headers['partition.hpp'] = Path(__file__).with_name('partition.hpp').read_text()
    cpu_only = cpu_only or sys.platform!='darwin' or os.getenv('ISC_PORTABLE')=='1'
    lib, info = load(Path(__file__).with_name(src).resolve(), headers, cpu_only, metal, cache)
    ptr = C.POINTER(C.c_int64)
    lib.create_session.argtypes = [C.c_char_p, C.POINTER(C.c_int)]
    lib.create_session.restype = C.c_void_p
    lib.destroy_session.argtypes = [C.c_void_p]
    lib.destroy_session.restype = None
    lib.run_search.argtypes = [C.c_void_p,ptr,*([C.c_uint]*(6 if method=='sparse' else 5)),ptr]
    lib.run_search.restype = C.c_int
    return lib, metal, info


class Native:
    """One compiled shape. Bind new immutable tables without recompiling it."""
    def __init__(self, plan, *, device='auto', workers=None, cache=True, method='auto'):
        if device not in ('cpu','auto','metal'):
            raise ValueError('device must be auto, cpu or metal')
        if workers is None:
            workers = int(os.getenv('ISC_WORKERS',min(10, os.cpu_count() or 1)))
        if type(workers) is not int or not 1<=workers<=64:
            raise ValueError('expected 1 to 64 workers')
        self._lock = Lock()
        self._shape = shape_of(plan)
        self.method = sparse.select(self._shape,method,device,plan.budget)
        if self.method=='dense' and len(plan.sizes)>64:
            raise BudgetError('dense source is limited to 64 coordinates')
        self._limbs = sparse.limbs(self._shape) if self.method=='sparse' else 0
        if self._limbs>64:
            raise OverflowError('sparse product exceeds 4096 bits')
        self._workers = workers
        self._device = device
        self.bind(plan)
        self._lib, source, self.cache_info = library(self._shape, device=='cpu', cache, self.method)
        gpu = C.c_int()
        self._ctx = self._lib.create_session(source.encode(), C.byref(gpu))
        if not self._ctx:
            raise RuntimeError('native session allocation failed')
        self._release = weakref.finalize(self, self._lib.destroy_session, self._ctx)
        self._gpu = bool(gpu.value)
        if device=='metal' and not self._gpu:
            self.close()
            raise RuntimeError('Metal unavailable')

    def close(self):
        with self._lock:
            self._release()

    def __enter__(self):
        return self

    def __exit__(self,*unused):
        self.close()

    def bind(self, plan):
        """Recheck safety and replace tables atomically. Grouping runs at query time."""
        with self._lock:
            if shape_of(plan) != self._shape:
                raise ValueError('new domains or term axes require recompilation')
            gates = tuple(f.values for f in plan.gates)
            table, peaks, fits = prepare(plan.candidates, tuple(f.values for f in plan.scores),
                                  gates, self._shape.words, self.method)
            if self._device=='metal' and not fits:
                raise OverflowError('Metal requires int32 costs and uint32 counts')
            self._table = (C.c_int64*len(table)).from_buffer(table)
            self._fits = fits
            self._peaks = peaks
            self._domains = plan.domains
            self._keys = plan._keys
            self._offsets = {}
            self._spans = []
            start = 0
            for i, keys in enumerate(self._keys or ()):
                for k, key in enumerate(keys):
                    self._offsets.setdefault(key, []).append((i,start+k))
                self._spans.append(slice(start,start+len(keys)))
                start += len(keys)
            self._gates = gates
            self._candidates = plan.candidates
            self._merge = bool(plan.merge)
            self._budget = min(plan.budget,2**31-1)
            self._choices = {}
            self.stats = {}
        return self

    def bind_scores(self, table):
        """Update dictionary scores for fixed domains, keys, gates and term axes."""
        with self._lock:
            if self._keys is None or type(table) is not dict:
                raise ValueError('declare score_table when creating the plan and pass a dict')
            scores = tuple(tuple(map(index, map(table.__getitem__, keys))) for keys in self._keys)
            data, peaks, fits = prepare(self._candidates, scores, self._gates, self._shape.words, self.method)
            if self._device=='metal' and not fits:
                raise OverflowError('Metal requires int32 costs and uint32 counts')
            self._table = (C.c_int64*len(data)).from_buffer(data)
            self._fits = fits
            self._peaks = peaks
            self.stats = {}
        return self

    def update_scores(self, changes):
        """Patch every occurrence of each supplied key, leaving all gates fixed."""
        with self._lock:
            if self._keys is None or type(changes) is not dict:
                raise ValueError('declare score_table and pass a dictionary of changes')
            # Stage the new snapshot. Recheck all touched term bounds before
            # publishing it, including when an edit lowers a previous maximum.
            data = type(self._table).from_buffer_copy(self._table)
            touched = set()
            for key, value in changes.items():
                value = index(value)
                if abs(value) >= 2**63:
                    raise OverflowError('edit exceeds native cost range')
                for i, k in self._offsets[key]:
                    touched.add(i)
                    data[k] = value
            peaks = list(self._peaks)
            for i in touched:
                peaks[i] = max(map(abs, data[self._spans[i]]))
            bound = sum(peaks)
            fits = self._candidates < 2**32 and bound < 2**31
            if bound >= 2**63 or (self._device=='metal' and not fits):
                raise OverflowError('edited costs exceed device range')
            self._table, self._peaks, self._fits = data, tuple(peaks), fits
            self.stats = {}
        return self

    @property
    def devices(self):
        return ('cpu','metal') if self._gpu and self._fits else ('cpu',)

    def certificate(self, *, scoring=True, merge=None):
        """Lean certificate for the current numeric snapshot and reduction."""
        from .proofs import native_certificate
        with self._lock:
            if not self._release.alive:
                raise RuntimeError('closed native session')
            return native_certificate(self, bool(scoring), self._merge if merge is None else bool(merge))

    def _call(self, mode, merge, device, incremental=False):
        width = self._limbs
        out = (C.c_int64*(8+3*width if width else 4))()
        status = self._lib.run_search(self._ctx,self._table,mode,merge,device=='metal',
                                      self._workers,self._budget,*([incremental] if width else []),out)
        if status==1:
            raise BudgetError('sparse joins exceed budget' if width else
                              'representative product exceeds native budget')
        if status==4:
            raise BudgetError('sparse messages exceed 256 MiB')
        if status:
            raise RuntimeError('native execution failed')
        if width:
            def wide(start):
                return sum((int(out[start+j]) % (1<<64)) << (64*j) for j in range(width))
            return out[0],wide(3),wide(3+width),wide(3+2*width),out[1],out[2],*out[3+3*width:]
        return tuple(out)

    def _solve(self, mode, device=None, merge=None, incremental=None):
        with self._lock:
            if not self._release.alive:
                raise RuntimeError('closed native session')
            if incremental is None:
                incremental = self.method=='sparse'
            if type(incremental) is not bool or (incremental and self.method!='sparse'):
                raise ValueError('incremental reuse requires a sparse session and a boolean switch')
            device = self._device if device is None else device
            merge = self._merge if merge is None else bool(merge)
            if device=='auto':
                if len(self.devices)==1:
                    device='cpu'
                else:
                    key = mode,merge
                    if key not in self._choices:
                        samples = {d:[] for d in self.devices}
                        reference = None
                        for r in range(4):
                            for d in self.devices[::(-1 if r%2 else 1)]:
                                start = perf_counter_ns()
                                result = self._call(mode,merge,d)
                                elapsed = perf_counter_ns()-start
                                if reference is not None and result != reference:
                                    raise ArithmeticError('CPU and Metal disagree')
                                reference = result
                                if r:
                                    samples[d].append(elapsed)
                        self._choices[key] = min(samples,key=lambda d:median(samples[d]))
                    device = self._choices[key]
            if device not in self.devices:
                raise ValueError('ineligible device')
            value, count, rank, distinct, *joins = self._call(mode,merge,device,incremental)
            self.stats = dict(device=device,method=self.method,merge=merge,distinct_candidates=distinct)
            if joins:
                self.stats.update(joined_cells=joins[0],peak_cells=joins[1],
                                  recomputed_cells=joins[2],recomputed_tables=joins[3],
                                  partitions_checked=joins[4],changed_tables=joins[5],
                                  reused_tables=len(self._domains)-joins[3],
                                  incremental=incremental,warm=bool(joins[6]))
            if not count:
                return Answer(None,0,None)
            return Answer(value,count,decode(self._domains,rank))

    def minimum(self, **options):
        return self._solve(1,**options)

    def maximum(self, **options):
        return self._solve(2,**options)

    def count(self, **options):
        return self._solve(0,**options).count

    def first(self, **options):
        return self._solve(0,**options).witness

    def exists(self, **options):
        return self.count(**options)!=0
