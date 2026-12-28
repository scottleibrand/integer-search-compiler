"""Emit C++ and Metal, then compile and run the two implementations beside the originals."""
from pathlib import Path
import sys, subprocess, tempfile, time, hashlib, argparse
from lowering import parse,prime
root=Path(__file__).resolve().parent
from native import compile_native
route=root/'route'
def swap(s,old,new):
    if s.count(old)!=1:raise ValueError('unexpected upstream code: '+old)
    return s.replace(old,new)

def generate(dest,limit,route=route):
    plan=parse((root/'search.py').read_text()).plan([i for i in range(5,limit+1) if prime(i)])
    plan.write(dest)
    src=(route/'low65.cpp').read_bytes()
    if hashlib.sha256(src).hexdigest()!='17dea7c9fe67a81862f85fc62e62dd3c52871b2b532280e3a18b2519af18f4e5':
        raise ValueError('low65.cpp changed')
    src=src.decode().replace('r.apply<true>','r.template apply<true>')
    # Byte comparison on the vector path needs BW as well as DQ.
    src=src.replace('defined(__AVX512DQ__)','defined(__AVX512DQ__) && defined(__AVX512BW__)')
    src=swap(src,'template<Mode F>struct Search{','''static void generated_collect(void*,U,I);
template<Mode F>struct Search{
    void* batch=nullptr;void* generated=nullptr;bool includeLong=false;''')
    src=swap(src,'void candidate(U x){','''void candidate(U x){
        if(includeLong){generated_collect(generated,x,mask);return;}''')
    src=swap(src,'I hit=group->hits(y,available);','''if(batch){collect(batch,y,valid);continue;}
                if(generated){generated_collect(generated,y,valid);continue;}
                I hit=group->hits(y,available);''')
    (dest/'low.hpp').write_text(src)
    # Preserve the original --route option. An archived Apple-only driver
    # uses the bundled integration, which also handles CPU-only systems.
    host=(route/'route.mm').read_bytes()
    if hashlib.sha256(host).hexdigest()=='9c01027e6f835c199604f27af0c25074c79909a9cd22a52a475eb579aebabb7a':
        host=(root/'route'/'route.mm').read_bytes()
    (dest/'bench.mm').write_bytes(host)
    return plan

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('rounds',type=int);ap.add_argument('workers',type=int)
    ap.add_argument('left',type=int);ap.add_argument('right',type=int)
    ap.add_argument('cut',type=int)
    ap.add_argument('--modes',default='012345')
    ap.add_argument('--audit',default='345')
    ap.add_argument('--cpu-only', action='store_true')
    ap.add_argument('--route',type=Path,default=route,help='directory containing low65.cpp and route.mm')
    args=ap.parse_args()
    if not args.modes.startswith('0') or any(c not in '012345678' for c in args.modes) or any(
            c not in '12345678' for c in args.audit):
        ap.error('modes must start with 0 and audits must be in 1..8')
    if not __debug__:raise RuntimeError('requires assertions')
    if not all((args.route/name).is_file() for name in ('low65.cpp','route.mm')):
        ap.error('pass --route DIR with the benchmark sources')
    with tempfile.TemporaryDirectory() as d:
        dest=Path(d)
        t=time.perf_counter()
        plan=generate(dest,41 if (args.left,args.right)==(47,888) else 1600,args.route)
        print('compile plan',len(plan.rows),'moduli,',plan.split,'tables,',len(plan.lookup),
              'slots, emit ms',round(1000*(time.perf_counter()-t),3),flush=True)
        t=time.perf_counter()
        compile_native('bench.mm','bench',cwd=d,extra=['-I'+str(root)],cpu=args.cpu_only)
        print('combined build seconds',round(time.perf_counter()-t,3),flush=True)
        subprocess.run(['./bench',*map(str,(args.rounds,args.workers,args.left,args.right,args.cut)),
                        args.modes,args.audit],cwd=d,check=True)
if __name__=='__main__':main()
