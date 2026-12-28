"""Every placement option against enumeration that shares no checking or solver code."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random
import importlib.util
import unittest

from isc_placement import check, check_sequence, order
from isc_placement.solve import propose, propose_many


def ok(s,a,ret):   # independent restatement of the rules
    H=s['hosts'];V=s['vms'];nw=s['existing_violations']=='no_worse';off=s['offline']
    if any(all(a[v]==h for v,h in f.items()) for f in s['forbidden_assignments']):return None
    mv=[v for v in V if V[v].get('current') not in(None,a[v])]
    if len(mv)>s['max_moves']:return None
    for h in H:
        now=[v for v in V if a[v]==h];was=[v for v in V if V[v].get('current')==h]
        if now and(h in off or h in ret):return None
        new=[v for v in now if v not in was]
        for r in('cpu','ram'):
            L=lambda vs:sum(F(V[v]['demand'][r]) for v in vs)
            if L(now)>F(H[h][r]) and not(nw and L(was)>F(H[h][r])):return None
            if nw and L(was)>F(H[h][r]) and L(new)>0:return None
        for sv,c in s['service_caps'].items():
            n=lambda vs:sum(V[v]['service']==sv for v in vs)
            if nw and n(was)>c:
                if n(new):return None
            elif n(now)>c:return None
        for p in s['apart']:
            if set(p)<=set(now) and not(nw and set(p)<=set(was)):return None
    if any(a[v] not in V[v]['eligible'] for v in V):return None
    pk=max((F(sum(F(V[v]['demand'][r]) for v in V if a[v]==h))/F(H[h][r]) for h in H if h not in off for r in('cpu','ram') if F(H[h][r])),default=F(0))
    return sum(V[v].get('move_cost',1) for v in mv),pk


def run(seed, cases):
    rng, C = Random(seed), {}
    for _ in range(cases):
        n = rng.randrange(2, 5); hs=[f'h{i}' for i in range(3)]
        H={h:dict(cpu=rng.randrange(1,8),ram=rng.choice([rng.randrange(9),'6.5'])) for h in hs}
        V={f'v{i}':dict(service=str(rng.randrange(2)),current=rng.choice(hs+[None]),eligible=rng.sample(hs,rng.choice([1,2,3,3])),move_cost=rng.randrange(4),demand=dict(cpu=rng.randrange(5),ram=rng.choice([0,1,2,'1.5',4]))) for i in range(n)}
        s=dict(hosts=H,vms=V,service_caps={'0':rng.randrange(3)},apart=[['v0','v1']] if rng.random()<.4 else [],offline=rng.choice([[],[],['h2']]),retire=rng.choice([0,0,1]),
          existing_violations=rng.choice(['forbid','no_worse']),max_moves=rng.randrange(1,4),
          forbidden_assignments=[{v:rng.choice(hs) for v in rng.sample(list(V),rng.randrange(1,3))} for _ in range(rng.randrange(3))])
        good=[]
        on=[h for h in hs if h not in s['offline']]
        for ret in combinations(on,s['retire']):
            for t in product(hs,repeat=n):
                a=dict(zip(V,t));sc=ok(s,a,ret);p=dict(assign=a,retired=list(ret))
                try: rc=check(s,p);got=(rc['cost'],F(rc['peak']))
                except ValueError: got=None
                assert got==sc,(s,p,got,sc)
                if sc:
                    mv=[v for v in V if V[v].get('current')!=a[v]];any_=False
                    for o in permutations(mv):
                        try: check_sequence(s,[dict(vm=v,to=a[v]) for v in o],ret);any_=True;break
                        except ValueError: pass
                    assert (order(s,p) is not None)==any_,(s,p)
                    good.append((sc,any_,tuple(t)))
        r=propose(s,20);best=min((g[0] for g in good),default=None)
        val=lambda r:(r['receipt']['cost'],F(r['receipt']['peak'])) if r['status']=='feasible' else None
        assert r['status']=='feasible' and r['solver_status']=='OPTIMAL' or r['status'].startswith('infeasible'),r
        assert val(r)==best,(s,r,best)
        b=min((g[0] for g in good if g[1]),default=None);e=propose(s,20,executable=True);assert val(e)==b,(s,e,b)
        if b is None and best: C['noorder']=C.get('noorder',0)+1; assert e['reason']
        C[r['status']]=C.get(r['status'],0)+1
        q=propose(s,20,peak_scale=1000)
        assert (val(q) is None)==(best is None) and (best is None or val(q)[0]==best[0] and val(q)[1]<=best[1]+F(n,1000)),(s,q,best)
        if C.get('many',0)<40 and good and len(good)<30:
            C['many']=C.get('many',0)+1
            m=[(val(x),tuple(x['plan']['assign'][v] for v in V)) for x in propose_many(s,99,20)]
            byA={}
            for sc,_,t in good: byA[t]=min(sc,byA.get(t,sc))
            assert [x for x,_ in m]==sorted(byA.values()) and len({t for _,t in m})==len(m),(s,m)
    return C


@unittest.skipUnless(importlib.util.find_spec("ortools"), "install solve extra")
class Oracle(unittest.TestCase):
    def test_options(self):
        seen = run(21, 150)
        for kind in ("feasible", "infeasible", "infeasible_unverified", "noorder"):
            self.assertIn(kind, seen)
