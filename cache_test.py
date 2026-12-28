"""Fresh-process layout cache checks. Uses a private disposable directory."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

child = """
import json,sys,time
from finite import compile_search
from finite import cache as storage
scale, width = map(int, sys.argv[1:3])
def score(x):
    return (x[0]-x[1])*scale
if sys.argv[3]=='hit':
    def forbid(*args, **kwargs):
        raise AssertionError('compiler called on a hit')
    storage.native.compile_native=forbid
start=time.perf_counter()
plan=compile_search([range(width),range(3)],score=score)
with plan.native(device='cpu',method='dense') as s:
    result=s.minimum()
    assert result.value==min(-2*scale,(width-1)*scale)
    print(json.dumps(dict(**s.cache_info,value=result.value,elapsed=time.perf_counter()-start)))
"""


def main():
    with TemporaryDirectory() as td:
        root=Path(td)
        path=root/'child.py'
        path.write_text(child)
        cache=root/'artifacts'
        def launch(scale=2, width=6, check='', directory=cache, **extra):
            env={**os.environ, 'PYTHONPATH':str(Path(__file__).resolve().parent),
                 'ISC_CACHE_DIR':str(directory),'ISC_CACHE_TAG':'test',**extra}
            return subprocess.Popen([sys.executable,'-B',path,str(scale),str(width),check],
                                    env=env,cwd=root,stdout=subprocess.PIPE,text=True)
        def finish(proc):
            data=proc.communicate(timeout=120)[0]
            if proc.returncode:
                raise RuntimeError(proc.returncode)
            return json.loads(data)
        pair=[launch(),launch(-3)]
        results=[finish(p) for p in pair]
        assert sorted(r['status'] for r in results)==['built','hit']
        assert results[0]['key']==results[1]['key']
        assert [r['value'] for r in results]==[-4,-15]
        again=finish(launch(scale=7,check='hit'))
        assert again['status']=='hit'
        print('Concurrent build serialized, new inputs re-evaluated, compiler skipped in fresh process',flush=True)
        key=again['key']
        binary=cache/f'isc-{key}.so'
        binary.write_bytes(b'incomplete')
        assert finish(launch())['status']=='built'
        assert finish(launch(check='hit'))['status']=='hit'
        changed=finish(launch(width=7))
        assert changed['key']!=key and changed['status']=='built'
        assert finish(launch(ISC_CACHE_TAG='different'))['key']!=key
        assert finish(launch(directory='off'))['status']=='disabled'
        print('Truncation recovery, layout change, build tag and disabled cache passed')
        from finite.cache import _root
        insecure=root/'insecure'
        insecure.mkdir()
        insecure.chmod(0o755)
        link=root/'link'
        link.symlink_to(cache,target_is_directory=True)
        for bad in (insecure,link):
            try:
                _root(bad)
            except PermissionError:
                continue
            raise AssertionError(bad)
        print('Shared and symlinked cache roots rejected')

if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    main()
