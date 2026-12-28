"""Test all list selectors with unbounded Python arithmetic and both C++ schedules."""
from pathlib import Path
from random import Random
import json,subprocess,sys,tempfile
from struct import pack
from lowering import parse,prime
from native import compile_native

here=Path(__file__).resolve().parent
src=(here/'search.py').read_text()
cases=[
    ('fixed','','primes'),
    ('prefix','stop','primes[:stop]'),
    ('groups','group','primes[group]'),
    ('group_prefix','group, stop','primes[group][:stop]'),
]

def make(fields,expression):
    return src.replace('x, valid in','x, valid, '+fields+' in').replace('in primes:', 'in '+expression+':')

def rejected(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("expected rejection")

def main(d):
    small=[p for p in range(5,1100) if prime(p)]
    large=[p for p in range(198000,200000) if prime(p)]
    rng=Random(9284)
    for mode,fields,expression in cases:
        source=make(fields,expression) if fields else src
        lists=[small+large]
        if mode=='groups':
            lists=[[],[3,3,5,7]+small[2:55],small[:21]]
            source=source.replace('2*x + 1','3*x + 37').replace('2**(j+1)','(3*j + 7)')
        if mode=='group_prefix':
            lists=[[],[3]+small[:60],large,small+large,large[::4]]
        plan=parse(source).window(lists if 'group' in mode else lists[0])
        assert plan.spec.selection==mode
        plan.write(d)
        ref=plan.spec
        with (d/'queries').open('wb') as f:
            for top,base in [(0,0),(1,0),(150,0),((1<<64)-1,0),
                             (0,(1<<64)-1),(150,(1<<64)-37),((1<<64)-1,(1<<64)-1)]:
                origin=(top<<64)+base
                data=[]
                for gi,ps in enumerate(lists):
                    for stop in [0,1,7,9,52,53,len(ps),len(ps)+7]:
                        for n in [1,7,8,9,31,32,33,63,65]:
                            for i in range(n):
                                x=[0,1,(1<<64)-1,2196376850869726373//2][i] if i<4 else rng.getrandbits(64)
                                if ps and i>=4 and i%2==0:
                                    # Force rare true hits on the last prime, including >32-bit squares.
                                    q=ps[-1]**ref.power
                                    if ref.scale%ps[-1]:
                                        t=ref.shifts[i%len(ref.shifts)]
                                        x=(t-ref.bias)*pow(ref.scale,-1,q)-origin
                                        x%=q
                                val=rng.getrandbits(32)
                                y=ref.scale*(origin+x)+ref.bias
                                ps1=ps if mode in ('fixed','groups') else ps[:stop]
                                h=sum(1<<j for j,s in enumerate(ref.shifts)
                                      if any((y-s)%(p**ref.power)==0 for p in ps1))
                                data.append((x,val,gi,stop,h | (int((h&val).bit_count()>=ref.need)<<31)))
                # Also check rapid changes of group and prefix and all short tails.
                data.extend(rng.sample(data,200))
                f.write(pack('<QQI',top,base,len(data)))
                for r in data: f.write(pack('<QIIII',*r))
        if mode=='fixed':
            subprocess.run([sys.executable,'-B',here.parent/'emit.py',here/'search.py',d/'fixed',
                            '--window','--upper','200000'],check=True)
            assert (d/'fixed/variable.hpp').exists()
        for extra in [[],['-DISC_DISABLE_IFMA']]:
            compile_native(here/'variable_check.cpp','check',cwd=d,extra=extra,cpu=True)
            subprocess.run(['./check'],cwd=d,check=True)
        print(mode,len(data)*7,'masks, decisions and callback order pass both builds',flush=True)
    (d/'source.py').write_text(source)
    (d/'lists.json').write_text(json.dumps(lists))
    subprocess.run([sys.executable,'-B',here.parent/'emit.py',d/'source.py',d/'cli',
                    '--prime-groups',d/'lists.json'],check=True)
    assert (d/'cli/variable.hpp').read_bytes()==(d/'variable.hpp').read_bytes()
    for bad in ['primes[group][stop:]','primes[0][:stop]','primes[group][:stop+1]',
                'primes[group][::stop]','primes[group][:f()]','primes[:stop]']:
        rejected(lambda:parse(make('group, stop',bad)))
    spec=parse(make('stop','primes[:stop]'))
    for bad in [[7,5],[3,3.0],[2],[5,15],[999983]]:
        rejected(lambda:spec.plan(bad))

if __name__=='__main__':
    if not __debug__:raise ValueError('requires assertions')
    with tempfile.TemporaryDirectory() as d:main(Path(d))
