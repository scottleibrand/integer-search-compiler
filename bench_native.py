"""Compare dense finite objectives and two original full-grid CPU controls."""
import argparse
import ctypes as C
from itertools import product
from math import prod
from pathlib import Path
import platform
import runpy
from statistics import median
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns

from finite import Answer, compile_search
from finite.bitsets import decode
from native import compile_native

root = Path(__file__).resolve().parent
sys.path.insert(0, str(root/'kernels'))
import compiler, fixtures, jobs


def controls(domains, pairs, table, workers, *, pins=False):
    if not 1<=workers<=64:
        raise ValueError('expected 1..64 workers')
    bias=max(0,1-min(table.values()))
    data=list(map(len,domains))
    for d in domains:
        data.extend([*d,*([0]*(32-len(d)))])
    data.extend(table[x,y,u,v]+bias for x,y in pairs for u in range(32) for v in range(32))
    grid=compiler.Grid(prod(map(len,domains)),len(data))
    header,_=compiler.emit(jobs.triangle,grid)
    with TemporaryDirectory() as td:
        d=Path(td).resolve()
        (d/'legacy.hpp').write_text(header)
        flags=['-dynamiclib'] if sys.platform=='darwin' else ['-shared','-fPIC']
        out=d/'control.so'
        compile_native(root/'finite/control.cpp',out,cwd=d,cpu=True,
                       extra=[*flags,'-fvisibility=hidden'])
        lib=C.CDLL(str(out))
    uint=C.c_uint32
    ptr=C.POINTER(uint)
    lib.check.argtypes=[ptr]
    lib.check.restype=C.c_int
    lib.run_control.argtypes=[ptr,uint,uint,ptr]
    lib.run_control.restype=None
    buf=(uint*len(data))(*data)
    assert lib.check(buf)==0

    if pins:
        lib.run_pins.argtypes=[ptr,uint,ptr]
        lib.run_pins.restype=None
        bins=[160]+[32*i+w for i,d in enumerate(domains) for w in d]

        def all_pins():
            result=(uint*(3*161))()
            lib.run_pins(buf,workers,result)
            return [Answer(result[3*i]-len(pairs)*bias,result[3*i+1],
                           decode(domains,result[3*i+2])) for i in bins]

        return all_pins

    def evaluate(legacy):
        result=(uint*3)()
        lib.run_control(buf,workers,legacy,result)
        v,n,r=result
        return Answer(v-len(pairs)*bias,n,decode(domains,r))

    def change(key, value, check=False):
        x,y,u,v=key
        buf[165+1024*pairs.index((x,y))+32*u+v]=value+bias
        if check:
            assert lib.check(buf)==0

    return {'hand':lambda:evaluate(False),'legacy':lambda:evaluate(True)},change


def compare(d, rounds, workers, device):
    mod=runpy.run_path(str(d/'radar/triangle/verify.py'))
    _,table=mod['table']()
    pairs=mod['pairs']
    def score(x):
        return sum(table[i,j,x[j],x[i]] for i,j in pairs)

    for bit in (0,1):
        domains=[[w for w in range(32) if mod['valid'](w) and (w>>i)&1==bit] for i in range(5)]
        # Independent unbounded original-order enumeration including the witness.
        opt=None
        ties=0
        for x in product(*domains):
            v=score(x)
            if opt is None or v<opt:
                opt,ties,witness=v,1,x
            elif v==opt:
                ties+=1
        assert (opt,ties)==[(0,3277),(0,164966)][bit]
        reference=Answer(opt,ties,witness)
        print('case',bit,'candidates',prod(map(len,domains)),reference,flush=True)
        variants,change=controls(domains,pairs,table,workers)
        start=perf_counter_ns()
        plan=compile_search(domains,score=score,score_table=table)
        ready=perf_counter_ns()
        with plan.native(device=device,workers=workers) as runner:
            built=perf_counter_ns()
            answer=runner.minimum()
            done=perf_counter_ns()
            assert answer==reference
            assert runner.stats['distinct_candidates']==[316368,175616][bit]
            print('initial_ms plan %.4f build %.4f first %.4f'%(
                (ready-start)/1e6,(built-ready)/1e6,(done-built)/1e6), runner.stats,flush=True)
            for dev in runner.devices:
                for merge in (False,True):
                    name=dev+('_grouped' if merge else '_raw')
                    variants[name]=lambda t=dev,g=merge: runner.minimum(device=t,merge=g)
            samples={k:[] for k in variants}
            keys=list(variants)
            for r in range(-1,rounds):
                for k in range(len(keys)):
                    label=keys[(k+r+1)%len(keys)]
                    fn=variants[label]
                    t=perf_counter_ns()
                    result=fn()
                    elapsed=perf_counter_ns()-t
                    assert result==reference,(label,result,reference)
                    if r>=0:
                        samples[label].append(elapsed/1e6)
            for label,values in samples.items():
                print(label,'median_ms',round(median(values),6),'samples',
                      ' '.join(f'{v:.5f}' for v in values))
            print('cpu raw/grouped %.3f hand/grouped %.3f'%(
                median(samples['cpu_raw'])/median(samples['cpu_grouped']),
                median(samples['hand'])/median(samples['cpu_grouped'])))
            # Include all frontend extraction and packing work for a single query
            # after compilation. Revalidate every new plan.
            full=[]
            for _ in range(min(rounds,9)):
                t=perf_counter_ns()
                runner.bind(compile_search(domains,score=score,score_table=table))
                result=runner.minimum(device='cpu')
                full.append((perf_counter_ns()-t)/1e6)
                assert result==reference
            print('compile_search + bind + grouped CPU median_ms',round(median(full),5),flush=True)
            # Each synthetic frame starts from the real table. Decrease one
            # entry used by the first minimizer, ensuring a new minimum of -1.
            # Preflight and validation are outside the timed updates.
            edits=[(i,j,witness[j],witness[i]) for i,j in pairs]
            expected={}
            for key in edits:
                change(key,table[key]-1,check=True)
                expected[key]=variants['hand']()
                assert expected[key].value==-1
                change(key,table[key])
            refresh=[]
            for key in edits:
                current=table.copy()
                current[key]-=1
                start=perf_counter_ns()
                answer=runner.bind_scores(current).minimum(device='cpu')
                refresh.append((perf_counter_ns()-start)/1e6)
                assert answer==expected[key]
            runner.bind_scores(table)
            print('full score refresh + grouped CPU median_ms',round(median(refresh),6))

            results={k:[] for k in variants}
            for r in range(4*len(edits)):
                key=edits[r%len(edits)]
                for k in range(len(keys)):
                    label=keys[(r+k)%len(keys)]
                    solve=variants[label]
                    start=perf_counter_ns()
                    if label in ('hand','legacy'):
                        change(key,table[key]-1)
                    else:
                        runner.update_scores({key:table[key]-1})
                    answer=solve()
                    elapsed=perf_counter_ns()-start
                    assert answer==expected[key],(key,label,answer,expected[key])
                    results[label].append(elapsed/1e6)
                    change(key,table[key])
                    runner.update_scores({key:table[key]})
            print('edit ties',*[v.count for v in expected.values()])
            for label,values in results.items():
                print('edit',label,'median_ms',round(median(values),6),'samples',
                      ' '.join(f'{v:.5f}' for v in values))
            print('edit cpu raw/grouped %.3f hand/grouped %.3f'%(
                median(results['cpu_raw'])/median(results['cpu_grouped']),
                median(results['hand'])/median(results['cpu_grouped'])),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',type=Path,required=True)
    ap.add_argument('--rounds',type=int,default=21)
    ap.add_argument('--workers',type=int,default=6)
    ap.add_argument('--device',choices=['auto','metal','cpu'],default='auto')
    args=ap.parse_args()
    if not 1<=args.workers<=64 or args.rounds<3:
        ap.error('provide 1 to 64 workers and at least three rounds')
    print(platform.system(),platform.machine(),platform.python_version(),
          args.workers,'workers',args.rounds,'rounds',args.device,'device',flush=True)
    with TemporaryDirectory() as td:
        d=Path(td)
        fixtures.extract(args.repo.resolve(),d)
        compare(d,args.rounds,args.workers,args.device)
