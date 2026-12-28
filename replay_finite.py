"""Compare objective-specific plans against original, pinned research code."""
from pathlib import Path
from time import perf_counter
from tempfile import TemporaryDirectory
from itertools import product
import argparse
import json
import runpy
import sys

from finite import compile_search


def radar(d, backend):
    mod = runpy.run_path(str(d/'radar/triangle/verify.py'))
    _, table = mod['table']()
    pairs = mod['pairs']

    def score(x):
        return sum(table[i, j, x[j], x[i]] for i,j in pairs)

    for bit in (0, 1):
        axes = [[w for w in range(32) if mod['valid'](w) and (w >> i)&1 == bit] for i in range(5)]
        start = perf_counter()
        plan = compile_search(axes, score=score, backend=backend)
        mid = perf_counter()
        answer = plan.minimum()
        done = perf_counter()
        assert (answer.value,answer.count) == [(0,3277),(0,164966)][bit]
        assert score(answer.witness) == 0
        assert all(v in a for v,a in zip(answer.witness, axes))
        stats = plan.explain()
        print(f'radar {bit} build_ms={(mid-start)*1000:.2f} solve_ms={(done-mid)*1000:.2f}', stats, answer, flush=True)
    mod['reverse'](table)


def retiming(d):
    mod = runpy.run_path(str(d/'aachen/retiming/screen.py'))
    grid = mod['GRID']
    windows = json.loads((d/'aachen/retiming/windows.json').read_text())
    for family in ('code', 'table'):
        lines = mod['MODEL']['LINES'][family]
        arcs = []
        ids = {name:i for i,(name,*_) in enumerate(lines)}
        for u,v in [('14','24'),('16','24'),('24','14')]:
            i,j = ids[u],ids[v]
            arcs.append((i,j,lines[j][1]-lines[i][1]-lines[i][4],lines[j][3]))
        costs = [mod['prices'](family,*w) for w in windows[family]]
        counts, survivors = mod['vectors'](family)
        axes = [grid]*len(lines)
        for rule in ('printed rules', 'Java', 'both'):
            low = 0 if rule == 'Java' else 5
            caps = [] if rule == 'printed rules' else [(i,z[3]) for i,z in enumerate(lines)]

            def allowed(x):
                return (all(low <= (t+x[j]-x[i]) % h <= 15 for i,j,t,h in arcs)
                        and all(2*abs(x[i]) <= h for i,h in caps))

            def feasible(x):
                return (all(low <= (t+x[j]-x[i]) % h <= 15 for i,j,t,h in arcs)
                        and all(2*abs(x[i]) <= h for i,h in caps)
                        and all(sum(row[x[i]] for i,row in enumerate(table)) <= cap for table,cap in costs))

            before = compile_search(axes, where=allowed)
            assert before.count() == counts[rule]
            start = perf_counter()
            plan = compile_search(axes, where=feasible)
            mid = perf_counter()
            n = plan.count()
            done = perf_counter()
            assert n == len(survivors[rule])
            assert list(plan.matches()) == survivors[rule]
            assert plan.exists() == bool(n)
            assert plan.first() == next(iter(survivors[rule]), None)
            print(f'retiming {family} {rule} visits={counts[rule]} survivors={n} '
                  f'build_ms={(mid-start)*1000:.2f} count_ms={(done-mid)*1000:.2f}',plan.stats,flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('enable assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo',type=Path,required=True)
    parser.add_argument('--backend',choices=('python','auto','numpy'),default='auto')
    args = parser.parse_args()
    sys.path.insert(0, str(Path(__file__).resolve().parent/'kernels'))
    import fixtures
    with TemporaryDirectory() as td:
        d = Path(td)
        fixtures.extract(args.repo.resolve(),d)
        radar(d,args.backend)
        retiming(d)
