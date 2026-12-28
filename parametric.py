"""Compile branches in one integer parameter to disjoint closed ranges."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Segment:
    lo: int
    hi: int
    output: tuple
    guards: tuple | None

    def certificate(self):
        """Prove the extracted branch conditions throughout this segment."""
        if self.guards is None:
            raise ValueError('recompute with record=True')
        from pathlib import Path
        source = Path(__file__).with_name('Parametric.lean').read_text()
        rows = ','.join(f'({a},{b})' for a,b in self.guards)
        return source + f"""
open PathBounds
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def trace : List (Int × Int) := [{rows}]
theorem stable (x : Int) (l : {self.lo} ≤ x) (r : x ≤ {self.hi}) :
    ∀ g ∈ trace, 0 ≤ g.1*x + g.2 :=
  valid trace l r (by decide +kernel)
#print axioms stable
"""


class Path:
    """Record a conjunction a*x+b >= 0 at the leftmost uncovered input."""
    def __init__(self, lo, hi, record=False):
        self.x, self.hi = lo, hi
        self.conditions = [] if record else None

    def require(self, a, b, strict=False):
        if type(a) is not int or type(b) is not int:
            raise ValueError('expected integer coefficients')
        if strict:
            b -= 1
        if a*self.x + b < 0:
            raise ArithmeticError('invalid affine witness')
        if a < 0:
            self.hi = min(self.hi, b//-a)
        if self.conditions is not None:
            self.conditions.append((a,b))

    def segment(self, output):
        return Segment(self.x, self.hi, tuple(output), None if self.conditions is None else tuple(self.conditions))


def partition(run, start, stop, *, record=False):
    """Run a trusted affine model once per proved cell in [start,stop)."""
    if type(start) is not int or type(stop) is not int or stop < start:
        raise ValueError('expected ordered integer endpoints')
    while start < stop:
        path = Path(start, stop-1, record)
        segment = path.segment(run(path))
        yield segment
        start = segment.hi+1


def first_hits(origin, target, split, max_step):
    """Partition steps 1..max_step by where an increasing grid first hits target.

    Each (lo,hi,inside) gives all steps whose first hit is below split
    (inside=True) or at least split. Runs are closed and maximal.
    """
    if (not all(type(x) is int for x in (origin,target,split,max_step))
            or not origin < target < split or max_step < 1):
        raise ValueError('expected integer origin < target < split and positive maximum step')
    d = target-origin-1
    last = None
    lo = 1
    while lo <= max_step:
        # q counts the steps strictly below target. Every step in this block
        # has the same q, so the hit itself is affine.
        q = d//lo
        hi = min(d//q, max_step) if q else max_step
        cut = (split-origin-1)//(q+1)
        for a,b,inside in ((lo,min(hi,cut),True),(max(lo,cut+1),hi,False)):
            if a > b:
                continue
            if last and last[2] == inside:
                last = (last[0],b,inside)
            else:
                if last:
                    yield last
                last = (a,b,inside)
        lo = hi+1
    yield last
