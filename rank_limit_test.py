"""Exercise the actual guarded worker, proposal path and forced forecast misses."""
import csv
from math import comb
from pathlib import Path
import subprocess

import isc
from examples.shift.trials import batches, reference
from finite import compile_sum
from isc.rules.rank_limit.source import first_excess


def oracle(m, n, stop, budget):
    """Independent integer bisection using the Python generating-function plan."""
    m, n = sorted((m, n))
    plan = compile_sum([range(m+n)]*m, order='strict')
    lo, hi = 0, stop
    while lo < hi:
        mid = (lo + hi)//2
        if plan.count_le(plan.minimum + mid) > budget:
            hi = mid
        else:
            lo = mid + 1
    return lo


def replay(suite):
    # Force a low guess, a high guess and a bypass, independent of the policy.
    checks = """
def sample : Request := #[[3],[8],[100],[1]]
#guard Opt0.guided sample 0 == 1
#guard Opt0.guided sample 12 == 1
#guard Opt0.guided sample 100 == 1
#guard Opt0.periodicSearch sample 0 == 1
#guard Opt0.periodicSearch sample 1 == 1
#guard Opt0.periodicSearch sample 100 == 1
#guard Opt0.usePeriod #[[8],[1000000000],[8000000001],[0]]
#guard !Opt0.usePeriod #[[9],[17000],[76501],[1]]
#print axioms Opt0.period_bound
#print axioms Opt0.dense_bound
#print axioms Opt0.guided_width
#print axioms Opt0.guided_ok
#print axioms Opt0.periodicSearch_ok
"""
    log = subprocess.run(['lean', '-j2', '-DwarningAsError=true', '--stdin'],
                         input=suite.source + checks, text=True, check=True,
                         stdout=subprocess.PIPE).stdout
    assert 'sorryAx' not in log
    print(log.strip())


def main():
    with isc.Suite(strict=True, only=['rank_limit']) as suite:
        f = suite.wrap(first_excess)
        replay(suite)
        path = Path(__file__).parent/'examples/exact_ranks/results/boundaries.csv'
        with path.open() as file:
            archive = list(csv.DictReader(file))
        assert len(archive) == 21
        for row in archive:
            m, n = int(row['m']), int(row['n'])
            k = int(row['last_U']) + 1
            budget = comb(m+n, m)//200
            assert int(row['tail_count']) <= budget < int(row['next_tail_count'])
            for args in [(m, n, m*n//2+1, budget), (n, m, m*n+1, budget)]:
                assert f.try_fast(*args) == k
                assert f.check(k, *args) == k
                assert f.check(k-1, *args) is None and f.check(k+1, *args) is None

        cases = []
        for m, n in [(2, 513), (5, 900), (7, 520), (8, 17000), (8, 10**9),
                     (9, 730), (12, 200), (13, 160)]:
            total = comb(m+n, m)
            for stop in (511, 512, m*n//2+1, m*n+1):
                for b in (-1, 0, 1, total//97, total//40, total//3, total//2,
                          total-1, total, 10**100):
                    cases.append((m, n, stop, b))
        want = [oracle(*r) for r in cases]
        assert f.try_many(cases, share=False) == want
        assert f.try_many(cases) == want
        for args, k in zip(cases, want):
            assert f.check(k, *args) == k
            assert f.check(k-1, *args) is None
        # Enlarged admission must not cause the dense planner to allocate.
        huge = (8, 10**9, 8*10**9+1, comb(10**9+8, 8))
        report = {}
        assert f.try_many([huge]*3, report=report) == [huge[2]]*3 and not report
        assert f.check(huge[2], *huge) == huge[2]
        for bad in [(9, 10**9, 10**9, 1), (2, 10**9+1, 10**9, 1),
                    (8, 10**9, 8*10**9+2, 0), (-1, 512, 512, 1),
                    (True, 20, 2, 1), (3, 8, -1, 0)]:
            assert f.try_fast(*bad) is None and f.check(0, *bad) is None

        count = 0
        for m, d, ns in batches():
            jobs = [(m, n, m*n+1, comb(m+n, m)//d) for n in ns]
            expected = reference(m, d, ns)
            assert f.try_many(jobs) == f.try_many(jobs, share=False) == expected
            count += len(jobs)
        print(f'{len(archive)} archived, {len(cases)} edge, {count} shift cases passed')


if __name__ == '__main__':
    main()
