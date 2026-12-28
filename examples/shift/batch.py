"""Secondary end-to-end check on nested comparison windows."""
import json
import random
import statistics
import subprocess as sp
import sys
import tempfile
from pathlib import Path
from bench import build, line, run
from trials import batches, reference


def measure(folder, names):
    programs = {}
    raw = {name:[] for name in names}
    rng = random.Random(747349)
    m,d,ns = batches()[2]
    values = rng.sample(range(10**9),m+max(ns))
    x,y = values[:m],values[m:]
    ranks = reference(m,d,ns)
    expected = []
    for n,k in zip(ns,ranks,strict=True):
        ds = sorted(a-b for a in x for b in y[:n])
        expected.append([ds[k-1],ds[-k]])
    request = line([m,d,len(ns),*x,*ns,*y])
    try:
        for name in names:
            build(name,folder,driver='Batch.lean')
            programs[name] = sp.Popen([str(folder/name)],stdin=sp.PIPE,stdout=sp.PIPE,text=True)
        for trial in range(6):
            for name in rng.sample(names,len(names)):
                ns_elapsed = run(programs[name],request,expected)
                if trial:
                    raw[name].append(ns_elapsed)
    finally:
        for p in programs.values():
            p.kill()
            p.wait()
    return dict(m=m,d=d,ns=ns,expected=expected,raw_ns=raw,
                median_ns={k:statistics.median(v) for k,v in raw.items()})


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('requires assertions')
    with tempfile.TemporaryDirectory() as directory:
        report = measure(Path(directory),sys.argv[1:] or ['Red','Blue','Direct'])
        print(report['median_ns'])
        Path('batch.json').write_text(json.dumps(report,indent=2)+'\n')
