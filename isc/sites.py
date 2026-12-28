"""Opt-in application adapters with exact AST fingerprints. No automatic patching."""
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
import ast
import ctypes
import inspect
import math
from pathlib import Path
import textwrap

from . import build, matcher

# Canonical AST signatures. See examples/sites, examples/sweep and examples/multisets.
KEYS = {
    '3e36e95346fe803b8602128b7fe680f03f44c02084216b8849dd0c4300c5297e':'submultisets',
    '6ad2e2dfca1350a517fe0776315fcb8d470a1d7a7941e17ef388a407dd4eff3d':'submultisets',
    '2041dc89ea143da5cb1fa4b3706260a3def677c0a8726cb92d857d3e5eb8099a':'maximin_threshold',
    '9d89de45ce68e5628f50d4fcf83e848b641bd9d94647911d94ef50904c0ee276':'wins_ties',
    'b57c87d04edc7b2a9fe4a200584e774fd9149bb751400fa5a5c54cbc954f6c58':'signed_rank',
}


def identify(node):
    return KEYS.get(build.digest(repr(matcher.shape(node)).encode()))


@lru_cache(maxsize=1)
def _kernel():
    from finite.cache import load
    lib,info=load(Path(__file__).with_name('signed.cpp'),{},True,'',True)
    fn=lib.signed_ranks
    fn.argtypes=[ctypes.c_int,ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p]
    fn.restype=ctypes.c_int
    return fn,info


def signed_rank(n, *, half=True):
    import numpy as np
    if type(n) not in (int,np.int64,np.int32) or not 0<=n<=1000:
        return None
    n=int(n)
    fn,_=_kernel()
    out=np.empty(n*(n+1)//2+1,dtype=np.float64)
    if fn(n,out.ctypes.data,half,None):
        return None
    return out


def wins_ties(x,y):
    # Only comparisons, including for real ASV timings. No rescaling or rounding.
    if type(x) not in (list,tuple) or type(y) not in (list,tuple):
        return None
    if len(x)*len(y)<1024:
        return None
    if len(x)>len(y):
        x,y=y,x
        flip=True
    else:
        flip=False
    for row in (x,y):
        for v in row:
            if type(v) is not int and (type(v) is not float or not math.isfinite(v)):
                return None
    if len(x)>=64 and len(set(x[:64]))<=16:
        a,b=Counter(x),Counter(y)
        if len(b)<len(y)//2:
            keys=sorted(b)
            j=wins=ties=less=0
            for v in sorted(a):
                while j<len(keys) and keys[j]<v:
                    less+=b[keys[j]]
                    j+=1
                wins+=a[v]*less
                ties+=a[v]*b[v]
            return (len(x)*len(y)-wins-ties if flip else wins),ties
    order=sorted(y)
    wins=ties=0
    for v in x:
        pos=bisect_left(order,v)
        wins+=pos
        if pos<len(y) and order[pos]==v:
            ties+=bisect_right(order,v,pos)-pos
    return (len(x)*len(y)-wins-ties if flip else wins),ties


class Site:
    """Tested native/Python adapters. These do not carry the Suite proof claim."""
    def __init__(self, fn):
        self.original=fn
        src=textwrap.dedent(inspect.getsource(fn))
        node,=ast.parse(src).body
        self.name=identify(node)
        found=matcher.live(fn,{matcher.shape(node):self.name})
        if not self.name or not found:
            raise ValueError('unrecognized application site')
        _,self.current,self.params=found
        self.source_hash=build.digest(src.encode())
        self.stats=Counter()
        self._rows={}
        if self.name=='submultisets':
            from sympy.functions.combinatorial.numbers import nC
            from .multisets import from_sympy
            self.select=from_sympy
            self.plan={}
            current=self.current
            self.current=lambda: current() and fn.__globals__.get('nC') is nC
        if self.name=='maximin_threshold':
            import numpy as np
            from sklearn.metrics import confusion_matrix
            from .sweep import maximin_threshold
            self.select=maximin_threshold
            unique=np.unique
            current=self.current

            def unchanged():
                env=fn.__globals__
                return (current() and env.get('np') is np and np.unique is unique
                        and env.get('confusion_matrix') is confusion_matrix
                        and env.get('float',fn.__builtins__.get('float')) is float)
            self.current=unchanged
        if self.name=='signed_rank':
            import numpy as np
            self.np=np
            self.bindings=(np.ones,np.zeros,np.float64)
            self.kernel,self.info=_kernel()

    def try_fast(self,*args):
        if self.name=='submultisets':
            self.plan.clear()
        if len(args)!=len(self.params) or not self.current():
            return None
        if self.name=='maximin_threshold':
            return self.select(*args)
        if self.name=='submultisets':
            return self.select(*args,self.plan)
        if self.name=='signed_rank':
            np=self.np
            if (self.original.__globals__.get('np') is not np or
                    (np.ones,np.zeros,np.float64)!=self.bindings):
                return None
            n=args[0]
            if type(n) in (int,np.int32,np.int64) and n in self._rows:
                return self._rows[n].copy()
            return signed_rank(n)
        return wins_ties(*args)

    def __call__(self,*args,**kwargs):
        if kwargs and self.name=='submultisets':
            self.plan.clear()
        result=None if kwargs else self.try_fast(*args)
        if result is None:
            self.stats['fallback']+=1
            return self.original(*args,**kwargs)
        self.stats['optimized']+=1
        return result

    def prepare(self,sizes,*,max_cells=8_000_000):
        """Replace the retained signed-rank rows. Empty input releases them."""
        if self.name!='signed_rank' or not self.current():
            raise ValueError('no active signed-rank site')
        self._rows=signed_batch(sizes,max_cells=max_cells)
        return self

    def receipt(self, revision):
        if not self.current():
            raise ValueError('stale site')
        path=Path(inspect.getsourcefile(self.original))
        kernel={'signed_rank':'signed.cpp','maximin_threshold':'sweep.py',
                'submultisets':'multisets.py'}.get(self.name)
        lemma={'maximin_threshold':'Sweep.lean','submultisets':'Multisets.lean'}.get(self.name)
        return dict(name=self.name, revision=revision, source=self.source_hash,
                    file=build.digest(path.read_bytes()), parameters=self.params,
                    adapter=build.digest(Path(__file__).read_bytes()),
                    kernel=build.digest(Path(__file__).with_name(kernel).read_bytes()) if kernel else None,
                    **({'lemma':build.digest(Path(__file__).with_name(lemma).read_bytes())}
                       if lemma else {}),
                    assurance='differential tests and algebraic lemmas only',
                    rollback='use original callable')


def signed_batch(sizes, *, half=True, max_cells=8_000_000):
    """Independent arrays from one prefix traversal. Caller owns all output buffers."""
    import numpy as np
    sizes=tuple(sizes)
    if any(type(x) not in (int,np.int64,np.int32) or not 0<=x<=1000 for x in sizes):
        raise ValueError('expected integer sizes from 0 to 1000')
    unique=sorted(set(map(int,sizes)))
    if not unique:
        return {}
    if sum(i*(i+1)//2+1 for i in unique)>max_cells:
        raise ValueError('signed-rank output budget exceeded')
    n=unique[-1]
    outputs={k:np.empty(k*(k+1)//2+1,dtype=np.float64) for k in unique}
    targets=(ctypes.c_void_p*(n+1))()
    for k,x in outputs.items():
        targets[k]=x.ctypes.data
    if _kernel()[0](n,outputs[n].ctypes.data,half,targets):
        raise MemoryError('signed-rank backend')
    return outputs
