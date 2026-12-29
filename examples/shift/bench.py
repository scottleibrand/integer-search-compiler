"""Run from this directory. Standard library only, Linux and Lean 4.35.0."""
import hashlib
import json
import platform
import random
import select
import statistics
import subprocess as sp
import sys
import tempfile
import time
from math import comb
from pathlib import Path

from trials import batches, reference, tiny

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def block(component):
    return (HERE / component).read_text() + '\n'


def build(name, dest, driver='Driver.lean'):
    entry = block(('Blue' if name == 'SDK' else name) + '.lean')
    if name == 'Direct':
        tail = (ROOT/'finite/RankTail.lean').read_text().removeprefix('import Std')
        prefix = (ROOT/'isc/RankPrefix.lean').read_text()
        entry = f'{tail}\nnamespace Plain\n{prefix}\nend Plain\n{entry}'
    src = block('Spec.lean') + block('Interval.lean') + entry + block(driver)
    if name == 'SDK':
        # Post-trial SDK. The two submitted entries above stay unchanged.
        api = (ROOT/'isc/FixedMemo.lean').read_text() + '\n' + (ROOT/'isc/RankExact.lean').read_text()
        caller = block(driver).replace('solve', 'RankExact.cutoffs').replace(
            ' correct ', ' RankExact.cutoffs_ok ').replace(
            '#print axioms correct', '#print axioms RankExact.cutoffs_ok')
        src = block('Spec.lean') + block('Interval.lean') + entry + api + '\n' + caller
    (dest / 'App.lean').write_text(src)
    start = time.perf_counter()
    proc = sp.run(['lean','-j2','-DwarningAsError=true','-c','App.c','App.lean'],
                  cwd=dest, stdout=sp.PIPE, text=True)
    log = proc.stdout
    if proc.returncode:
        raise RuntimeError(log)
    assert 'sorryAx' not in log
    for line in log.splitlines():
        if 'depends on axioms:' in line:
            assert set(line.split('[')[1].split(']')[0].split(', ')) <= {
                'propext','Quot.sound','Classical.choice'}
    sp.run(['leanc','-O3','-o',name,'App.c'], cwd=dest, check=True)
    return dict(build_seconds=round(time.perf_counter()-start,3), evidence=log.splitlines(),
                source_sha256=hashlib.sha256(src.encode()).hexdigest())


def line(fields):
    return ' '.join(map(str, fields)) + '\n'


def ranks(m,jobs):
    return line([0,m]+[v for pair in jobs for v in pair])


def fixtures():
    for i,(m,d,ns) in enumerate(batches()):
        jobs = [(n,comb(m+n,m)//d) for n in ns]
        truth = reference(m,d,ns)
        yield f'batch{i}', ranks(m,jobs), truth
        yield f'single{i}', ranks(m,jobs[:1]), truth[:1]
    rnd = random.Random(10041)
    actual = json.loads((ROOT/'examples/runtime/results.json').read_text())['wilcoxon']['measures']['ns']
    large = rnd.sample(range(1_000_000_000), 17008)
    for title,x,y,d in [('runtime',actual['selected'],actual['numpy'],40),
                        ('too_small',[1,2,3],[5,6,7],40),
                        ('boundary',[1,2],[4,5,6,7],15),
                        ('large',large[:8],large[8:],200)]:
        a = sorted(i-j for i in x for j in y)
        k, = reference(len(x),d,[len(y)])
        truth = [] if k == 0 else [a[k-1],a[-k]]
        yield title, line([1,len(x),d,*x,*y]), truth


def run(p, request, expected):
    p.stdin.write(request)
    p.stdin.flush()
    if not select.select([p.stdout],[],[],20)[0]:
        raise TimeoutError('20 s limit')
    answer = p.stdout.readline()
    if not answer:
        raise RuntimeError(f'solver exited {p.poll()}')
    ns, result = answer.split(' ',1)
    assert json.loads(result) == expected, (result[:180],expected[:10])
    return int(ns)


def evaluate(folder, names):
    report = dict(machine=platform.machine(), lean=sp.check_output(['lean','--version'],text=True).strip())
    report['entries'] = entries = {name:build(name,folder) for name in names}
    tests = dict((key,(request,truth)) for key,request,truth in fixtures())
    report['answers'] = {key:truth for key,(_,truth) in tests.items()}
    procs = {}
    try:
        for name in names:
            p = sp.Popen([str(folder/name)], stdin=sp.PIPE, stdout=sp.PIPE,text=True)
            procs[name] = p
            entries[name]['tiny'] = sum(len(t) for _,_,t in tiny())
            for m,jobs,truth in tiny():
                run(p,ranks(m,jobs),truth)
            entries[name]['raw_ns'] = {key:[] for key in tests}
        rnd = random.Random(9278)
        for stage in range(6):
            for key,(request,truth) in tests.items():
                for name in rnd.sample(names,len(names)):
                    entry = entries[name]
                    if 'incomplete' in entry:
                        continue
                    try:
                        ns = run(procs[name],request,truth)
                    except (TimeoutError, RuntimeError) as ex:
                        entry['incomplete'] = [key, stage, str(ex)]
                        procs[name].kill()
                        continue
                    if stage:
                        entries[name]['raw_ns'][key].append(ns)
        for name, entry in entries.items():
            if 'incomplete' in entry:
                print(name, entry['incomplete'])
                continue
            summary = {k:statistics.median(t) for k,t in entry['raw_ns'].items()}
            entry['median_ns'] = summary
            entry['sum_batch_ns'] = sum(v for k,v in summary.items() if k.startswith('batch'))
            status = Path(f'/proc/{procs[name].pid}/status').read_text()
            entry['peak_kib'] = int(status.split('VmHWM:')[1].split()[0])
            assert entry['peak_kib'] <= 300000
            print(name,summary,entry['sum_batch_ns'],entry['peak_kib'])
    finally:
        for p in procs.values():
            p.kill()
            p.wait()
    return report


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('requires assertions')
    if sys.argv[1:2] == ['--build']:
        # Compile the same code used in the benchmark into a persistent executable.
        dest = Path(sys.argv[3]).absolute()
        dest.mkdir(exist_ok=False)
        if sys.argv[2] not in ('Blue', 'Red', 'Direct', 'SDK'):
            raise ValueError('unknown solver')
        print(build(sys.argv[2],dest))
        sys.exit(0)
    with tempfile.TemporaryDirectory() as name:
        result = evaluate(Path(name),sys.argv[1:] or ['Red','Blue'])
        outfile = 'control.json' if sys.argv[1:] == ['Direct'] else 'results.json'
        if sys.argv[1:] == ['SDK']:
            outfile = 'sdk.json'
        Path(outfile).write_text(json.dumps(result,indent=2)+'\n')
