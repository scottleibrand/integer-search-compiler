"""Lower candidate-dependent prime lists to an exact, CPU-only grouped scan."""
from pathlib import Path
from string import Template
from views import prime


class VariablePlan:
    """Compile a finite family once. The candidate can select a group and/or prefix."""
    def __init__(self, spec, primes):
        self.spec = spec
        self.groups = ([tuple(primes)] if spec.selection in ('fixed','prefix') else
                       [tuple(group) for group in primes])
        if not self.groups or len(self.groups)>1_000_000 or sum(map(len,self.groups))>1_000_000:
            raise ValueError('expected groups totaling at most one million rows')
        if any(type(p) is not int for g in self.groups for p in g) or any(
                not prime(p) or p==2 for p in {p for g in self.groups for p in g}):
            raise ValueError('expected odd primes')
        # Keep group order, including duplicate rows. Never sort across a prefix boundary.
        self.qs = [tuple(p**spec.power for p in g) for g in self.groups]
        if any(any(a>b for a,b in zip(g,g[1:])) for g in self.qs):
            raise ValueError('each prime list must be nondecreasing')
        qmax = max((q for g in self.qs for q in g), default=1)
        if qmax >= 1<<36:
            raise ValueError('variable CPU moduli must be below 2^36')
        first = spec.shifts[0]
        self.powers = first>0 and first&(first-1)==0 and all(
            x==first<<i for i,x in enumerate(spec.shifts))
        self.limit = max(spec.shifts) if self.powers else qmax
        small = [q for g in self.qs for q in g if q<=self.limit]
        if sum(small)>8_000_000:
            raise ValueError('variable residue table outside budget')
        self.index = all(len({t%q for t in spec.shifts})==len(spec.shifts) for q in small)
        # For x = H*2^64 + hi*2^b + lo, fold the origin into a per-row
        # bias < q. The last term below includes that bias.
        def bound(b):
            return spec.scale*((1<<b)-1)+(qmax-1)*(1<<(64-b))
        self.bits = min(range(12,52),key=bound)
        self.ceiling = bound(self.bits)
        self.vector = self.ceiling < 1<<52
        # For powers, ceil(B/q) is safe above this exact cutoff. Below
        # that point compute a fully corrected remainder, including wide q.
        self.tight = ((max(spec.shifts)<<52)//((1<<52)-self.ceiling)
                      if self.vector and self.powers else qmax)
        self.tight = min(qmax, self.tight)

    def cpu(self):
        s = self.spec
        def values(xs):
            return ','.join(str(v)+'ull' for v in xs)
        sizes = [len(g) for g in self.qs]
        qs = [q for g in self.qs for q in g]
        return Template(Path(__file__).with_name('variable.hpp.in').read_text()).substitute(
            scale=s.scale,bias=s.bias,mask=s.mask,need=s.need,targets=values(s.shifts),
            shift=max(0,s.shifts[0].bit_length()-1) if self.powers else 0,
            sizes=values(sizes),moduli=values(qs or [1]),index=int(self.index),
            limit=self.limit,tight=self.tight,bits=self.bits,vector=int(self.vector),
            groups=int(s.selection in ('groups','group_prefix')),
            prefix=int(s.selection in ('prefix','group_prefix')))

    def write(self,folder):
        folder=Path(folder)
        folder.mkdir(exist_ok=True,parents=True)
        (folder/'variable.hpp').write_text(self.cpu())
