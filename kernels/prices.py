"""End-to-end cold stream comparison on 26 fixed timetables with changing prices."""
from array import array
from pathlib import Path
from random import Random
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter
import argparse
import json
import runpy
import subprocess

from build_family import build
import fixtures
import families
import jobs


def check(d, job, frames, rounds, rows=False):
    source = d/'aachen'/'tariffs'
    reference = runpy.run_path(str(source/'check.py'))
    queries = [q for name in ('prices', 'tight')
               for q in json.loads((source/(name+'.json')).read_text())]
    triples = [reference['trips'](q['family'], q['shifts']) for q in queries]
    a = array('I', (d/'charge'/'data.bin').read_bytes())
    out = array('I', (d/'charge'/'expected.bin').read_bytes())
    start = perf_counter()
    fam = families.compile_job(job, a)
    build(fam, d, cpu=True, rows=rows)
    print('analysis_and_build_s', round(perf_counter()-start, 4), flush=True)
    # Edit prices in the original chronological order. Recompute the affected
    # optimum by the pinned Python solver before packing that edit in reverse.
    rng = Random(412)
    changes = 0
    expected = bytearray()
    with (d/'series.bin').open('wb') as f:
        for _ in range(frames):
            i = rng.randrange(len(queries))
            prices = queries[i]['prices']
            j = rng.randrange(len(prices))
            prices[j] += rng.randint(1, 1000)
            optimum = reference['best_route'](triples[i], prices)
            changes += (optimum != out[i])
            out[i] = optimum
            a[1+i*a[0]+3+5*(len(prices)-1-j)] = prices[j]
            a.tofile(f)
            expected.extend(out.tobytes())
    print('frames', frames, 'changed_optima', changes, 'checked_answers', frames*len(out), flush=True)
    assert changes > 0
    samples = {'run': [], 'full': []}
    if rows:
        samples['rows'] = []
    modes = list(samples)
    for k in range(rounds):
        shift = k%len(modes)
        for mode in modes[shift:]+modes[:shift]:
            start = perf_counter()
            with (d/'series.bin').open('rb') as f:
                result = subprocess.run(['./adaptive',mode,'0'], stdin=f, cwd=d, check=True, capture_output=True)
            elapsed = 1000*(perf_counter()-start)
            if result.stdout != expected:
                raise AssertionError('reference mismatch')
            samples[mode].append(elapsed)
            print('process_ms', k, mode, round(elapsed,4), result.stderr.decode().strip())
    reuse, full = (median(samples[k]) for k in ['run', 'full'])
    if rows:
        row = median(samples['rows'])
        print('rows_ms', round(row,4), 'reuse/rows', round(reuse/row,3), 'full/rows', round(full/row,3))
    print('median_ms', 'reuse', round(reuse,4), 'full', round(full,4), 'ratio', round(full/reuse,3))


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', type=Path, required=True)
    ap.add_argument('--frames', type=int, default=192)
    ap.add_argument('--rounds', type=int, default=10)
    ap.add_argument('--rows', action='store_true')
    args = ap.parse_args()
    with TemporaryDirectory() as td:
        d = Path(td)
        fixtures.extract(args.repo.resolve(), d)
        job = next(x for x in fixtures.fixture(d,d) if x[1] is jobs.charge)
        check(d, job, args.frames, args.rounds, args.rows)
