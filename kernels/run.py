"""Rebuild fixtures and benchmark from a local public checkout. Python 3.10 or newer."""
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter
import argparse,subprocess,sys
import compiler,fixtures

root=Path(__file__).resolve().parent
sys.path.insert(0, str(root.parent))
from native import compile_native

def build(name,fn,g,d,cpu_only):
    start=perf_counter()
    cpu,metal=compiler.emit(fn,g)
    (d/'generated.hpp').write_text(cpu)
    (d/'generated.metal').write_text(metal)
    print(f'build {name} emit_ms {(perf_counter()-start)*1000:.4f}',flush=True)
    start=perf_counter()
    compile_native(root/'runner.mm', 'runner', cwd=d, cpu=cpu_only, extra=['-DCONTROL='+fn.__name__])
    print(f'host_compile_s {perf_counter()-start:.3f}',flush=True)

def measure(name,d,args):
    times=[[] for _ in range(6 if name.startswith("charge") else 3)]
    cmd=['./runner',str(args.workers),str(args.rounds)]
    p=subprocess.run(cmd,cwd=d,stdout=subprocess.PIPE,text=True)
    print(p.stdout,end='',flush=True)
    p.check_returncode()
    for line in p.stdout.splitlines():
        if line.startswith('time '):
            _,rep,mode,ms=line.split()
            times[int(mode)].append(float(ms))
    has_gpu = not any(line.startswith('device CPU workers ') for line in p.stdout.splitlines())
    assert all(len(t)==(args.rounds if m!=2 or has_gpu else 0) for m,t in enumerate(times))
    ref,cpu=map(median,times[:2])
    gpu=median(times[2]) if has_gpu else None
    if len(times)>3:print("matched_layout_ms",name,*map(median,times[3:]))
    timing,ratio = ('n/a','n/a') if gpu is None else (f'{gpu:.6f}',f'{ref/gpu:.3f}')
    print(f'median_ms {name} {ref:.6f} {cpu:.6f} {timing}  ratios {ref/cpu:.3f} {ratio}',flush=True)
    return int(next(s.split()[1] for s in p.stdout.splitlines() if s.startswith('required_rows ')))
def main():
    if not __debug__:raise ValueError('requires assertions')
    ap=argparse.ArgumentParser()
    checkout=next((p/'public' for p in root.parents if p.name=='work' and (p/'public'/'.git').exists()),None)
    ap.add_argument('--repo',type=Path,default=checkout,required=checkout is None)
    ap.add_argument('--rounds',type=int,default=15)
    ap.add_argument('--workers',type=int,default=10)
    ap.add_argument('--cpu-only', '--cpu', action='store_true')
    ap.add_argument('--only',nargs='*')
    args=ap.parse_args()
    with TemporaryDirectory() as td:
        d=Path(td)
        fixtures.extract(args.repo,d)
        jobs=fixtures.fixture(d,d)
        cases=[]
        for name,fn,count,words,steps,width,depth in jobs:
            if args.only and name not in args.only:continue
            # Start without a history hint. The checked pass records the maximum
            # dependency lag over all cells. The reduced run rechecks every read.
            label=name+'_full' if steps>1 else name
            build(label,fn,compiler.Grid(count,words,steps,width,steps),d/name,args.cpu_only)
            required=measure(label,d/name,args)
            if steps>1:
                assert required<=depth
                build(name,fn,compiler.Grid(count,words,steps,width,required),d/name,args.cpu_only)
                assert measure(name,d/name,args)==required
            cases.append(name)
        if args.only:assert set(cases)==set(args.only)
if __name__=='__main__':main()
