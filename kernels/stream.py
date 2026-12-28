"""Generate a checked-family executable and test automatic selection on unseen inputs."""
from array import array
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from time import perf_counter
import argparse
import subprocess

import families
import fixtures
import jobs

from build_family import build


def edits(fn, original, count, rng, dense=False):
    """Perturb packed tables. Synthetic changes are for testing the algorithm."""
    a = original[:]
    for k in range(count):
        if fn is jobs.charge:
            batches = (len(a)-1)//a[0]
            ids = range(batches) if dense else [rng.randrange(batches)]
            for i in ids:
                base = 1+i*a[0]
                j = base+3+5*rng.randrange(a[base])
                a[j] += rng.randint(1,1000)
        elif fn is jobs.triangle:
            for j in rng.sample(range(165, len(a)), 64):
                a[j] += rng.randint(1,100)
        elif fn is jobs.codes:
            for j in rng.sample(range(4, 121, 4), 4):
                a[j] ^= 1 << rng.randrange(30)
        elif fn is jobs.shifts:
            # Change a price cap and a wait table entry.
            a[122+41*rng.randrange(a[0])] += rng.randint(1,1000)
            j = 3+27*rng.randrange(3)+rng.randrange(25)
            a[j] = (a[j]+rng.randint(1,20))%30
        else:
            raise ValueError(fn)
        yield a[:]


def replay(job, d, args):
    name, fn = job[:2]
    a = array('I', (d/'data.bin').read_bytes())
    begin = perf_counter()
    fam = families.compile_job(job, a)
    proof = perf_counter()-begin
    build(fam, d, args.cpu)
    elapsed = perf_counter()-begin-proof
    assert fam.grid.depth == job[-1]
    for dense in ([False, True] if fn is jobs.charge else [False]):
        print('family', name, 'dense' if dense else 'sparse', 'depth', fam.grid.depth,
              'variable', sum(l<h for l,h in fam.limits), 'analysis_s', round(proof,4),
              'build_s', round(elapsed,3), flush=True)
        seen = set()
        with (d/'frames.bin').open('wb') as output:
            def send(frame):
                data = frame.tobytes()
                assert data not in seen
                seen.add(data)
                output.write(data)
            send(a)
            for n, salt in [(args.train-1, 0), (args.test, 1)]:
                for frame in edits(fn, a, n, Random(args.seed+salt), dense):
                    send(frame)
        with (d/'frames.bin').open('rb') as frames:
            proc = subprocess.run(['./adaptive', 'audit', str(args.train)], cwd=d,
                                  stdin=frames, stderr=subprocess.STDOUT, stdout=subprocess.PIPE, text=True)
            print(proc.stdout, end='', flush=True)
            proc.check_returncode()


def main():
    if not __debug__:
        raise ValueError('requires assertions')
    parser = argparse.ArgumentParser()
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--train', type=int, default=12)
    parser.add_argument('--test', type=int, default=24)
    parser.add_argument('--seed', type=int, default=598)
    parser.add_argument('--cpu', '--cpu-only', action='store_true')
    parser.add_argument('--only', nargs='+')
    args = parser.parse_args()
    if args.train < 2 or args.test < 1:
        parser.error('need at least two training frames and one test frame')
    with TemporaryDirectory() as td:
        d = Path(td)
        fixtures.extract(args.repo.resolve(), d)
        cases = fixtures.fixture(d, d)
        if args.only and set(args.only) - {job[0] for job in cases}:
            parser.error('unknown job name')
        for job in cases:
            if not args.only or job[0] in args.only:
                replay(job, d/job[0], args)


if __name__ == '__main__':
    main()
