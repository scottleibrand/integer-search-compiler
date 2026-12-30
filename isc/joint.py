"""Exact range of the count of rows with every property, from partial joint counts.

Adapted from squarefree-remainders/applications/reliability/endpoints.py.
See examples/joint/README.md. No search and no dependency.
"""
from pathlib import Path


class JointRange:
    """Every integer q from 0 through high is possible, and no other."""

    def __init__(self, size, counts, table):
        self.size = size
        self.counts = counts
        self.high = min(counts.values())
        self._table = table

    def __repr__(self):
        return f'JointRange(0..{self.high})'

    def witness(self, q):
        """Rows per exact pattern, as {mask: count}, with q complete rows."""
        if type(q) is not int or not 0 <= q <= self.high:
            raise ValueError('outside the certified integer range')
        return {s: a+b*q for s, (a, b) in self._table.items() if a+b*q}

    def certificate(self):
        """Lean source proving this range for these counts. See check_lean.verify."""
        rows = sorted(self.counts.items())
        model = Path(__file__).with_name('Joint.lean').read_text()
        return model + f"""
set_option maxRecDepth 65536
namespace Replay
open ISC.Joint
def rows : List (Nat × Int) := {rows}

theorem range (q : Int) : possible {(1 << self.size)-1} rows q ↔ 0 ≤ q ∧ q ≤ {self.high} :=
  accepted _ _ _ (by decide +kernel) q

#print axioms range
end Replay
"""


def joint_range(size, counts):
    """Certify which totals are possible for rows having all `size` properties.

    counts maps a bit mask of properties to the number of rows having at least
    those properties. Mask 0 is the number of rows and is required. Any other
    proper subsets may be present or missing. Malformed input raises ValueError.

    None means inconclusive. The range may still be the full 0..min(counts),
    or smaller, or the counts may contradict each other.
    """
    if type(size) is not int or size < 1:
        raise ValueError('expected a positive number of properties')
    if type(counts) is not dict:
        raise ValueError('expected a plain dict of counts')
    counts = dict(counts)
    full = (1 << size)-1
    if any(type(s) is not int or not 0 <= s < full or type(c) is not int or c < 0
           for s, c in counts.items()) or 0 not in counts:
        raise ValueError('expected proper masks, nonnegative counts and the row count at mask 0')
    high = min(counts.values())
    # Rows with exactly pattern s number a+b*q. A strict superset is a larger
    # integer, so it is already in the table.
    table = {full: (0, 1)}
    for s in sorted(counts, reverse=True):
        a, b = counts[s], 0
        for t, (u, v) in table.items():
            if t & s == s:
                a -= u
                b -= v
        # Affine in q, so the least value on 0..high is at an end.
        if min(a, a+b*high) < 0:
            return None
        table[s] = a, b
    return JointRange(size, counts, table)
