"""Measure fresh-process build, cached startup and repeated native solves."""
import argparse
from contextlib import redirect_stdout
from itertools import product
import io
import json
import os
from pathlib import Path
import runpy
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from finite import compile_search

root=Path(__file__).resolve().parent


def example(name, data):
    if name=='chain':
        from sparse_demo import score, valid
        return [range(3)]*96, score, valid
    if name=='radar':
        mod=runpy.run_path(str(data/'radar/triangle/verify.py'))
        with redirect_stdout(io.StringIO()):
            _,table=mod['table']()
        pairs=mod['pairs']
        domains=[[w for w in range(32) if mod['valid'](w) and (w>>i)&1] for i in range(5)]
        def cost(x):
            return sum(table[i,j,x[j],x[i]] for i,j in pairs)
        return domains,cost,None

    mod=runpy.run_path(str(data/'aachen/retiming/screen.py'))
    lines=mod['MODEL']['LINES']['code']
    ids={name:i for i,(name,*_) in enumerate(lines)}
    arcs=[]
    for u,v in [('14','24'),('16','24'),('24','14')]:
        i,j=ids[u],ids[v]
        arcs.append((i,j,lines[j][1]-lines[i][1]-lines[i][4],lines[j][3]))
    def allowed(x):
        return (all(5 <= (t+x[j]-x[i])%h <= 15 for i,j,t,h in arcs)
                and all(2*abs(x[i])<=line[3] for i,line in enumerate(lines)))
    # With the score omitted all feasible assignments tie. Return their
    # exact count and the first witness in product order.
    return [mod['GRID']]*len(lines),None,allowed


def child(name,data,device):
    domains,score,valid=example(name,data)
    plan=compile_search(domains,score=score,where=valid,backend='python')
    start=perf_counter_ns()
    with plan.native(device=device,workers=6) as search:
        loaded=perf_counter_ns()
        result=search.minimum(incremental=False)
        elapsed=(perf_counter_ns()-loaded)/1e6
        print(json.dumps(dict(**search.cache_info,load_ms=(loaded-start)/1e6,
                              answer_ms=elapsed,**search.stats,
                              value=result.value,count=result.count,witness=result.witness)),flush=True)
        times=[]
        for _ in range(31):
            t=perf_counter_ns()
            answer=search.minimum(incremental=False)
            times.append((perf_counter_ns()-t)/1e6)
            assert answer==result
        print(json.dumps(dict(solve_ms=median(times))),flush=True)


def check(name,data,reference):
    domains,score,valid=example(name,data)
    plan=compile_search(domains,score=score,where=valid,backend='python')
    times=[]
    for _ in range(3 if name=='radar' else 15):
        t=perf_counter_ns()
        py=plan.minimum()
        times.append((perf_counter_ns()-t)/1e6)
        assert [py.value,py.count]==reference[:2]
    if name=='chain':
        assert reference==[95,2**49,[0,1]*48]
    elif name=='radar':
        assert reference==[0,164966,[1,2,5,9,17]]
    else:
        choices=[x for x in product(*domains) if valid(x)]
        assert len(choices)==3645
        assert reference==[0,len(choices),list(choices[0])]
    print('Python solve median_ms',round(median(times),6),flush=True)


def parent(args):
    with TemporaryDirectory() as td:
        data=Path(td)
        names=['chain']
        if args.repo:
            sys.path.insert(0,str(root/'kernels'))
            import fixtures
            fixtures.extract(args.repo.resolve(),data)
            names+=['aachen','radar']
        for name in names:
            print(name,flush=True)
            samples=[]
            for i in range(args.repeats+1):
                cmd=[sys.executable,'-B',str(Path(__file__).resolve()),'--child',name,
                     '--data',td,'--device',args.device]
                env={**os.environ,'ISC_CACHE_DIR':str(data/'cache')}
                start=perf_counter_ns()
                with subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True,env=env) as p:
                    line=p.stdout.readline()
                    first=(perf_counter_ns()-start)/1e6
                    second=p.stdout.readline()
                    if p.wait():
                        raise RuntimeError('child failed')
                rec=json.loads(line)
                rec.update(json.loads(second))
                rec['first_ms']=first
                actual=[rec.pop(k) for k in ('value','count','witness')]
                if not i:
                    ref=actual
                    key=rec['key']
                    print('optimum',ref[0],'ties',ref[1],'key',key[:12])
                assert actual==ref and rec.pop('key')==key
                assert rec['status']==('hit' if i else 'built')
                print(' '.join(f'{k}={v:.6f}' if type(v) is float else f'{k}={v}'
                               for k,v in rec.items()),flush=True)
                samples.append(rec)
            print('warm medians',*(f'{k}={median(row[k] for row in samples[1:]):.6f}'
                                   for k in ('first_ms','load_ms','answer_ms','solve_ms')),flush=True)
            check(name,data,ref)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',type=Path,help='optional checkout of the public research data')
    ap.add_argument('--device',choices=('auto','cpu'),default='auto')
    ap.add_argument('--repeats',type=int,default=5)
    ap.add_argument('--child',help=argparse.SUPPRESS)
    ap.add_argument('--data',type=Path,help=argparse.SUPPRESS)
    args=ap.parse_args()
    if args.repeats<1:
        ap.error('at least one warm repeat required')
    if args.child:
        child(args.child,args.data,args.device)
    else:
        parent(args)
