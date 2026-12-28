"""Independent differential and rejected-input tests. Use Metal when available."""
import sys
from random import Random
from struct import pack
from subprocess import run
from tempfile import TemporaryDirectory
from pathlib import Path
from lowering import parse,prime
from search import scan
from native import compile_native
root=Path(__file__).resolve().parent
source=(root/'search.py').read_text()
def cases():
    primes=[n for n in range(5,1601) if prime(n)]
    yield 'routeA',source,primes,2,1,2,[2**j for j in range(1,17)],6
    yield 'extended',source.replace('range(16)','range(18)'),[3]+primes[:110],2,1,2,[2**j for j in range(1,19)],6
    yield 'no_lut',source,primes[-40:],2,1,2,[2**j for j in range(1,17)],6
    # Include both vectorized table formats, arithmetic collisions, q|scale,
    # the allowed 2**32 literal and a power-of-two suffix close to a square.
    yield 'mixed',source,[3]+primes,2,1,2,[2**j for j in range(1,17)],6
    # The first two rows fit the unreduced 24-bit prefix, but 257² overflows.
    for name,ps in [('packed_edge',[5,7]), ('byte_fallback',[5,7,257])]:
        yield name,source.replace('2*x + 1','255*x + 1'),ps,255,1,2,[2**j for j in range(1,17)],6
    yield 'constant',(source.replace('2*x + 1','25*x + 2').replace('2**(j+1)','4294967296')),primes[:18],25,2,2,[2**32]*16,6
    yield 'offset',(source.replace('2*x + 1','3*x + 37').replace('2**(j+1)','(3*j + 7)')
        .replace('p**2','p**3').replace('>= 6','>= 3')), [3,5,7,11,13,17,19],3,37,3,[3*j+7 for j in range(16)],3
    yield 'collision',(source.replace('2*x + 1','x').replace('range(16)','range(10)')
        .replace('2**(j+1)','j*9').replace('>= 6','>= 1')), [3,5,7],1,0,2,[j*9 for j in range(10)],1

def test(folder,metal,cpu_only):
    rng=Random(7339)
    n=1031
    for name,src,ps,a,b,k,shifts,need in cases():
        plan=parse(src).plan(ps)
        if name in ('routeA','packed_edge','byte_fallback'):
            assert plan.pack_low == (name!='byte_fallback')
            assert ('uint low=' in plan.metal()) == plan.pack_low
        plan.write(folder)
        if name=='routeA':
            cooperative,independent=plan.metal().split('inline uint mask_one')
            assert '#pragma unroll' not in cooperative
            assert independent.count('#pragma unroll 8')==2
        if name=='packed_edge':
            assert 'mask_one' not in plan.metal()
        xs=[0,1,2**63-1,2**63,2**64-1,2**64-2,2196376850869726373//2]
        # Construct exact targets and residues just before a wrap, including
        # ones near the unsigned 64-bit ceiling where random tests rarely hit.
        for p in ps:
            q=p**k
            if a%p==0:continue
            for r in (shifts[-1],q-1,0):
                xs.append(2**64-1-((a*(2**64-1)+b-r)*pow(a,-1,q))%q)
        xs+= [rng.getrandbits(64) for _ in range(n-len(xs))]
        valid=[0xffffffff]*8+[rng.getrandbits(len(shifts)) for _ in range(n-8)]
        expected=[]
        for x,v in zip(xs,valid):
            mask=0
            for p in ps:
                for j,s in enumerate(shifts):
                    if (a*x+b-s)%(p**k)==0:mask|=1<<j
            expected.append(mask|(((mask&v).bit_count()>=need)<<31))
        if name=='routeA':
            assert list(scan(zip(xs,valid),ps))==[(x,y&65535) for x,y in zip(xs,expected) if y>>31]
        with (folder/'cases.bin').open('wb') as f:
            f.write(pack('<III',n,len(ps),max(1,len(plan.lookup))))
            for ty,arr in [('Q',xs),('I',valid),('I',expected)]:
                f.write(pack(f'<{n}{ty}',*arr))
        compile_native(root/'check.cpp','test',cwd=folder,cpu=cpu_only)
        result=run(['./test'],cwd=folder)
        if result.returncode == 77:
            if metal:raise RuntimeError('Metal required but unavailable')
            report='CPU'
        else:
            result.check_returncode()
            report='CPU + both Metal schedules'
        print(name,n,report,'masks and decisions passed',flush=True)

def reject():
    for bad in [source.replace('2*x','x*x'),source.replace('yield x, mask','print(mask)'),
                source.replace('mask |=','mask +='),source.replace('range(16)','range(32)'),
                source.replace('p**2','p**x'),source+'\nprint(3)']:
        try:parse(bad)
        except ValueError:continue
        raise AssertionError(bad)
    for primes in ([2,3],[5,5],[7,5],[9],[99991],[10007]):
        try:parse(source).plan(primes)
        except ValueError:continue
        raise AssertionError(primes)
    print('12 rejected specifications or domains passed')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    import argparse
    parser=argparse.ArgumentParser()
    backend=parser.add_mutually_exclusive_group()
    backend.add_argument('--metal',action='store_true',help='require Metal')
    backend.add_argument('--cpu-only',action='store_true')
    args=parser.parse_args()
    reject()
    with TemporaryDirectory() as d:test(Path(d),args.metal,args.cpu_only)
