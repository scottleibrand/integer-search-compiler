"""Crossing independence, stale artifacts, source bindings, transport and batching."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import isc
from examples.sites.port import exceed


def alternate(n,a,b):
    result=0
    for t in range(0,n):
        result=result+(b+t*a)
    return result


def wrong(n,a,b):
    return sum(b+t*a for t in range(1,n))


def reordered(n,b,a):
    return sum(a*i+b for i in range(n))


def threshold(n,a,b,k):
    for t in range(0,n):
        if k <= b+t*a:
            return t
    return n


def run(cache):
    with isc.Suite(cache=cache,strict=True) as s:
        assert not s.report['cache_hit']
        f=s.wrap(exceed)
        assert f.receipt()['plugin']=='rank_limit'
        import json
        saved=json.loads(json.dumps(f.receipt()))
        assert f.matches_receipt(saved)
        assert not f.matches_receipt(dict(saved,parameters=list(reversed(saved['parameters']))))
        assert not f.matches_receipt(dict(saved,site_sha256='changed'))
        assert not f.matches_receipt(dict(saved,proof=dict(saved['proof'],binary='changed')))
        assert f.check(True,2,3,4,1) is None
        assert f.check(0,0,0,0,-1)==0
        assert f.check(0,8,17000,10**30,0) is None
        for m,n in [(0,0),(1,2),(3,5),(5,3)]:
            for stop in (0,1,4,20):
                for cap in (-1,0,1,3,4,22,55,56,57):
                    args=m,n,stop,cap
                    oracle=exceed(*args)
                    for proposed in {-1,0,stop,stop+1,oracle-1,oracle,oracle+1}:
                        assert f.check(proposed,*args)==(oracle if proposed==oracle else None)
        assert not s.wrap(wrong).plugin and not s.wrap(reordered).plugin
        a=s.wrap(alternate)
        assert a.try_fast(50,2,4)==alternate(50,2,4)
        assert a.check(1,1,1,1) is None
        g=s.wrap(threshold)
        assert g.try_many([(2,1,2,3),(4,0,1,0),(4,True,1,0)])==[1,None,None]
        args=[(i,2,1) for i in range(2000)]
        assert a.try_many(args)==[alternate(*t) for t in args]
        with patch.object(s,'_roundtrip',return_value=b'wrong-request|1'):
            assert f.check(1,3,3,2,1) is None
        assert s.error
    with isc.Suite(cache=cache,strict=True) as s:
        assert s.report['cache_hit']
        original=s._roundtrip
        with patch.object(s,'_roundtrip',side_effect=lambda packet:original(packet)[:-1]):
            assert s.wrap(alternate).try_fast(2,2,4) is None
        assert s.error
    path=next(p for p in Path(cache).glob('guard-*') if not p.suffix)
    path.write_bytes(b'broken')
    with isc.Suite(cache=cache,strict=True) as s:
        assert not s.report['cache_hit']
        assert s.wrap(threshold).try_fast(10,1,2,3)==1


if __name__=='__main__':
    with TemporaryDirectory() as folder:
        run(folder)
    print('Proposal, matching, batch, cache recovery and malformed response tests passed')
