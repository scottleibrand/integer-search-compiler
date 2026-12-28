"""Test the loaded SysV symbol against the Lean byte literal and exact sums."""
from array import array
import ctypes as c
import json
import platform
from pathlib import Path
import random
import re
from statistics import median
import subprocess as sp
from tempfile import TemporaryDirectory
from time import perf_counter_ns as now

base=Path(__file__).resolve().parent
B=1<<64
rng=random.Random(882)


class Pair(c.Structure):
    _fields_=[('lo',c.c_uint64),('hi',c.c_uint64)]


def words(ds):
    value=0
    out=array('Q')
    for d in ds:
        value+=d
        out.append(value%B)
    return out


def trial(d):
    assert platform.machine()=='x86_64' and platform.system()=='Linux'
    spec=(base/'Carry.lean').read_text()
    expected=bytes(json.loads(re.search(r'^def expected := (.*)$',spec,re.M)[1]))
    start=now()
    sp.run(['g++','-O3','-march=native','-shared','-fPIC',base/'control.cpp',
            base/'carry.S','-o',d/'native.so'],check=True)
    lib=c.CDLL(str(d/'native.so'))
    assert c.string_at(lib.isc_carry,len(expected))==expected
    for fn in (lib.isc_carry,lib.portable,lib.repeat):
        fn.argtypes=[c.c_void_p,c.c_size_t]+([c.c_int] if fn is lib.repeat else [])
        fn.restype=Pair
    native_time=now()-start
    start=now()
    prefix=Path(sp.check_output(['lean','--print-prefix'],text=True).strip())
    sp.run(['lean','-DwarningAsError=true','-c',d/'bench.c','Bench.lean'],cwd=base,check=True)
    link=prefix/'lib/lean'
    sp.run(['cc','-O3','-march=native','-I',prefix/'include',d/'bench.c','-L',link,
            f'-Wl,-rpath,{link}','-lleanshared','-o',d/'control'],check=True)
    lean_time=now()-start
    vectors=[[],[0],[B-1,1],[B-1]*12,[0,1,0,B-1,B-1,2],[1<<63]*50]
    vectors.extend([rng.randrange(B) for _ in range(rng.randrange(200))] for _ in range(500))
    for ds in vectors:
        a=words(ds)
        for f in (lib.isc_carry,lib.portable):
            r=f(*a.buffer_info())
            assert r.lo+B*r.hi==sum(ds)
    # The pointwise increment bound is necessary.
    invalid=words([B])
    assert lib.isc_carry(*invalid.buffer_info()).hi==0
    runs={}
    for j in range(10):
        for line in sp.check_output([d/'control'],text=True).splitlines():
            n,t,lo,hi=map(int,line.split())
            ds=[0x9e3779b97f4a7c15]*n
            a=words(ds)
            truth=sum(ds)
            assert (lo,hi)==(truth%B,128*(truth//B))
            row=runs.setdefault(n,dict(lean=[],cpp=[],asm=[]))
            if j:
                row['lean'].append(t/128)
            for which in (j%2,1-j%2):
                ts=now()
                r=lib.repeat(*a.buffer_info(),which)
                elapsed=now()-ts
                assert (r.lo,r.hi)==(lo,hi)
                if j:
                    row[('cpp','asm')[which]].append(elapsed/128)
    return dict(bytes=expected.hex(),cases=len(vectors),native_build_ns=native_time,
                lean_build_ns=lean_time,raw_ns=runs,
                median_ns={n:{k:median(v) for k,v in r.items()} for n,r in runs.items()})


if __name__=='__main__':
    with TemporaryDirectory() as td:
        print(json.dumps(trial(Path(td)),indent=2))
