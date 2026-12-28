"""The full-period question for the bundled power-of-two scan."""
from pathlib import Path
from time import perf_counter
from loops.lowering import parse, prime


def main():
    source = (Path(__file__).parent/'loops'/'search.py').read_text()
    ps = [p for p in range(5,1601) if prime(p)]
    plan = parse(source).plan(ps)
    start = perf_counter()
    result = plan.period()
    print('period_ms', round(1000*(perf_counter()-start), 3))
    print('primes',len(ps),'period_digits',len(str(result.length)),
          'peak_states',result.peak_states,'exceptional',result.exceptional_moduli)
    print('fraction_with_at_least_six',result.passing/result.length)
    # Independently verify every histogram entry by binomial inversion.
    from math import prod, comb
    for j in range(17):
        ways = comb(16,j)*prod(p*p-16+j for p in ps)
        total = sum(comb(16-h,j-h)*result.counts[h] for h in range(j+1))
        assert ways == total
    for j, x in enumerate(result.witnesses):
        assert x is not None and 0 <= x < result.length
        assert sum(any((2*x+1-2**e)%(p*p)==0 for p in ps) for e in range(1,17)) == j
    print('All 17 bins and witnesses verified.')


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    main()
