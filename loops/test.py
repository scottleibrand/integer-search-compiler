"""Independent differential and rejected-input tests. Default CPU only. Use --metal on a Mac."""
import sys
from random import Random
from struct import pack
from subprocess import run
from tempfile import TemporaryDirectory
from pathlib import Path
from lowering import parse,prime
from search import scan
root=Path(__file__).resolve().parent
source=(root/'search.py').read_text()
def cases():
    primes=[n for n in range(5,1601) if prime(n)]
    yield 'routeA',source,primes,2,1,2,[2**j for j in range(1,17)],6
    yield 'extended',source.replace('range(16)','range(18)'),[3]+primes[:110],2,1,2,[2**j for j in range(1,19)],6
    yield 'no_lut',source,primes[-40:],2,1,2,[2**j for j in range(1,17)],6
    yield 'offset',(source.replace('2*x + 1','3*x + 37').replace('2**(j+1)','(3*j + 7)')
        .replace('p**2','p**3').replace('>= 6','>= 3')), [3,5,7,11,13,17,19],3,37,3,[3*j+7 for j in range(16)],3
    yield 'collision',(source.replace('2*x + 1','x').replace('range(16)','range(10)')
        .replace('2**(j+1)','j*9').replace('>= 6','>= 1')), [3,5,7],1,0,2,[j*9 for j in range(10)],1

def test(folder,metal):
    rng=Random(7339)
    n=1031
    for name,src,ps,a,b,k,shifts,need in cases():
        plan=parse(src).plan(ps)
        plan.write(folder)
        xs=[0,1,2**63-1,2**63,2**64-1,2**64-2,2196376850869726373//2]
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
        flags=['-x','objective-c++','-fobjc-arc','-framework','Foundation','-framework','Metal'] if metal else []
        run(['c++','-O3','-std=c++20',*flags,'-I'+str(folder),str(root/'check.cpp'),'-o','test'],cwd=folder,check=True)
        run(['./test'],cwd=folder,check=True)
        print(name,n,'CPU + both Metal schedules' if metal else 'CPU','masks and decisions passed',flush=True)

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
    reject()
    with TemporaryDirectory() as d:test(Path(d),'--metal' in sys.argv)
