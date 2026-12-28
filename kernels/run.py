"""Rebuild fixtures and benchmark from a local public checkout. Python 3.10 or newer."""
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter
import argparse,subprocess,sys
import compiler,fixtures

root=Path(__file__).resolve().parent

def build(name,fn,g,d):
    start=perf_counter()
    cpu,metal=compiler.emit(fn,g)
    (d/'generated.hpp').write_text(cpu)
    (d/'generated.metal').write_text(metal)
    print(f'build {name} emit_ms {(perf_counter()-start)*1000:.4f}',flush=True)
    start=perf_counter()
    subprocess.run(['xcrun','clang++','-O3','-march=native','-std=c++20','-fobjc-arc','-fblocks',
                    '-framework','Foundation','-framework','Metal','-I'+str(d),
                    '-DCONTROL='+fn.__name__,str(root/'runner.mm'),'-o','runner'],cwd=d,check=True)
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
    assert all(len(t)==args.rounds for t in times)
    ref,cpu,gpu=map(median,times[:3])
    if len(times)>3:print("matched_layout_ms",name,*map(median,times[3:]))
    print(f'median_ms {name} {ref:.6f} {cpu:.6f} {gpu:.6f}  ratios {ref/cpu:.3f} {ref/gpu:.3f}',flush=True)
    return int(next(s.split()[1] for s in p.stdout.splitlines() if s.startswith('required_rows ')))
def main():
    if not __debug__:raise ValueError('requires assertions')
    ap=argparse.ArgumentParser()
    checkout=next((p/'public' for p in root.parents if p.name=='work' and (p/'public'/'.git').exists()),None)
    ap.add_argument('--repo',type=Path,default=checkout,required=checkout is None)
    ap.add_argument('--rounds',type=int,default=15)
    ap.add_argument('--workers',type=int,default=10)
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
            build(label,fn,compiler.Grid(count,words,steps,width,steps),d/name)
            required=measure(label,d/name,args)
            if steps>1:
                assert required<=depth
                build(name,fn,compiler.Grid(count,words,steps,width,required),d/name)
                assert measure(name,d/name,args)==required
            cases.append(name)
        if args.only:assert set(cases)==set(args.only)
if __name__=='__main__':main()
