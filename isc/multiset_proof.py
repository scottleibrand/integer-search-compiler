"""Opt-in Lean replay for concrete polynomial proposals and claimed answers."""
from collections import Counter
from math import prod
from pathlib import Path


def _naturals(values):
    if type(values) not in (list,tuple) or any(type(x) is not int or x<0 for x in values):
        raise ValueError('expected plain natural numbers')
    return list(values)


class Certificate:
    """Replay a complete (untruncated) core and optionally nearby requests.

    The concrete proof checks the proposed coefficients and final counts in
    Lean. A bad proposal or claim must fail during verification. Only trusted
    code should be given to the separate general-purpose Lean runner.
    """
    def __init__(self, base, proposal, claims=()):
        self.base = tuple(_naturals(base))
        self.proposal = tuple(_naturals(proposal))
        self.claims = tuple((tuple(_naturals(c)), *_naturals([k,n])) for c,k,n in claims)

    def certificate(self):
        base = _naturals(self.base)
        row = _naturals(self.proposal)
        if len(row) != sum(base)+1:
            raise ValueError('expected a complete polynomial')
        bits = prod(c+1 for c in base).bit_length()
        radix = 1 << (8*((bits+7)//8))
        model = Path(__file__).with_name('Multisets.lean').read_text()
        out = [model, f"""
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace Replay
open ISC.Multisets
def core : List Nat := {base}
def proposed : List Nat := {row}
def radix : Nat := {radix}

theorem concrete (k : Nat) : coeff proposed k = (totals core).count k := by
  apply accepted core proposed radix
  all_goals decide +kernel

theorem core_ok : histogram core = (fun k => (coeff proposed k : Int)) :=
  funext (fun k => by simp [histogram, concrete])

#print axioms concrete
"""]
        for i,(caps,k,n) in enumerate(self.claims):
            caps = _naturals(caps)
            k,n = _naturals([k,n])
            common = Counter(base) & Counter(caps)
            old = list((Counter(base)-common).elements())
            new = list((Counter(caps)-common).elements())
            rest = list(common.elements())
            out.append(f'theorem answer{i} : histogram {caps} {k} = {n} := by')
            if not old:
                out.append(f'''  rw [same_hist (show List.Perm {caps} ({new} ++ core) by decide +kernel),
      sharing, core_ok]''')
            elif len(old) == len(new):
                out.append(f'''  rw [← anchor core {caps} {rest} {old} {new}
      (by decide +kernel) (by decide +kernel) (by decide +kernel), core_ok]''')
            else:
                raise ValueError('expected a superset of the core or equal dimensions')
            out.append('  decide +kernel')
            if i == 0 or i+1 == len(self.claims):
                out.append(f'#print axioms answer{i}')
        return '\n'.join(out)+'\nend Replay\n'
