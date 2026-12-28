"""Run with python3 -B bench_products.py. SciPy controls are optional."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, expm1, log1p
import platform
from random import Random
from statistics import median
from time import perf_counter

from products import ProductProgram, _power


def sign(v):
    return (v > 0)-(v < 0)


def report(name, rows, truth, compiler, controls, rounds=5):
    expected = [truth(*a) for a in rows]
    clocks = {label: [] for label in ['compiled', *controls]}
    errors = {}
    for i in range(rounds):
        for label in list(clocks)[i % len(clocks):]+list(clocks)[:i % len(clocks)]:
            _power.cache_clear()
            tic = perf_counter()
            fn = compiler() if label == 'compiled' else controls[label]
            results = [fn(*a) for a in rows]
            clocks[label].append((perf_counter()-tic)*1000)
            errors[label] = sum(x != y for x, y in zip(expected, results, strict=True))
            if label == 'compiled':
                assert errors[label] == 0
    print(name, len(rows), 'rows,', rounds, 'rotating rounds, medians including compile and binding')
    for label, times in clocks.items():
        print(f'{label:25} {median(times):10.3f} ms {median(times)/median(clocks["compiled"]):9.2f}x',
              errors[label], 'differences')
    print(flush=True)


def odds():
    p = ProductProgram('comb(a,x+d)*comb(b,n-x-d) - comb(a,x)*comb(b,n-x)')
    return lambda a,b,n,x,d: p(a=a,b=b,n=n,x=x,d=d).sign()


def ratio(a, b, n, x, d):
    # Independent adjacent-table recurrence. No factorials.
    top = bot = 1
    for i in range(x, x+d):
        top *= (a-i)*(n-i)
        bot *= (i+1)*(b-n+i+1)
    return sign(top-bot)


def full(a, b, n, x, d):
    return sign(comb(a,x+d)*comb(b,n-x-d)-comb(a,x)*comb(b,n-x))


def likelihood():
    p = ProductProgram('(501/500)**k * (499/500)**(n-k) - 1')
    return lambda n,k: p(n=n,k=k).sign()


def integers(n, k):
    return sign(501**k * 499**(n-k) - 500**n)


def growth():
    p = ProductProgram('(x/n)**n - 1')
    return lambda n: p(x=n+1,n=n).rounded()


def precise(n):
    return float((Decimal(n+1)/n)**n-1)


def small_power(n):
    return float(Fraction(n+1,n)**n-1)


def cutoff():
    p = ProductProgram('(501/500)**k*(499/500)**(n-k) - 1')
    return lambda n: p.search('k', 0, n+1, n=n).positive.start


def cutoff_float(n):
    return int(-n*log1p(-.002)/(log1p(.002)-log1p(-.002)))+1


def cutoff_decimal(n):
    a = Decimal('1.002').ln()
    b = Decimal('.998').ln()
    return int(-n*b/(a-b))+1


def thresholds():
    # Deliberately hard cases from rational approximants to -log(q)/log(p/q).
    inputs = [(n,) for n in (832498445, 2500495333, 3332993778, 5833489111,
                             9166482889, 14999972000, 174166174889, 363332321778,
                             537498496667, 900830818445, 1438329315112, 10**12)]
    with localcontext() as ctx:
        ctx.prec = 50
        with localcontext() as more:
            more.prec = 120
            reference = [cutoff_decimal(n) for n, in inputs]
        assert reference == [cutoff_decimal(n) for n, in inputs]
        assert reference[0] == 416665472  # Independently proved in Likelihood.lean
        from unittest.mock import patch
        q = ProductProgram('(501/500)**k*(499/500)**(n-k) - 1')
        def counts():
            answers = [q.search('k', 0, n+1, n=n) for n, in inputs]
            assert [r.positive.start for r in answers] == reference
            return [r.steps for r in answers]
        with patch('products._hint', return_value=None):
            baseline = counts()
        print('Probes with and without hints', counts(), baseline)
        print('First cutoff, compiled/log1p/decimal50:',
              cutoff()(inputs[0][0]), cutoff_float(inputs[0][0]), reference[0])
        report('Strict likelihood threshold, stress cases', inputs, cutoff_decimal,
               cutoff, {'log1p analytic':cutoff_float, 'decimal50 analytic':cutoff_decimal})


def main():
    print(platform.python_implementation(), platform.python_version(), platform.machine())
    rng = Random(185)
    tables = []
    for _ in range(96):
        a,b = rng.randrange(9000,12000),rng.randrange(9000,12000)
        n = rng.randrange(8000,11000)
        x = n*a//(a+b) + rng.randrange(-12,12)
        tables.append((a,b,n,x,rng.randrange(1,9)))
    report('Fixed-margin table probability ordering', tables, ratio, odds,
           {'math.comb':full, 'hand recurrence':ratio})
    rows = [(n, n//2+n//2000+rng.randrange(-4,5)) for n in range(45000,54600,200)]
    with localcontext() as ctx:
        ctx.prec = 50
        report('Binomial likelihood ratio, p=.501 versus p=.5', rows, integers, likelihood,
               {'integer powers':integers, 'log1p':lambda n,k: sign(k*log1p(.002)+(n-k)*log1p(-.002)),
                'decimal50':lambda n,k: sign(Decimal('1.002')**k * Decimal('.998')**(n-k)-1)})
        inputs = [(n,) for n in range(8000,10400,50)]
        report('Compounded growth rounded once', inputs, small_power, growth,
               {'Fraction':small_power, 'decimal50':precise,
                'expm1/log1p':lambda n: expm1(n*log1p(1/n))})
        inputs = [(10**12+12347*i,) for i in range(256)]
        with localcontext() as more:
            more.prec = 120
            reference = [precise(n) for n, in inputs]
        assert reference == [precise(n) for n, in inputs]
        report('Trillion periods, Decimal reference at 50 and 120 digits', inputs, precise,
               growth, {'decimal50':precise, 'expm1/log1p':lambda n: expm1(n*log1p(1/n)),
                        'direct binary64':lambda n: (1+1/n)**n-1})
    thresholds()
    try:
        import numpy as np
        import scipy
        from scipy.stats import hypergeom
    except ImportError:
        return
    print('SciPy',scipy.__version__, 'NumPy',np.__version__)
    for n in (10**6, 10**8, 10**9):
        vals = np.arange(50)+n//2
        rows = [(n,n,n,int(x),1) for x in vals[:-1]]
        check = odds()
        assert all(check(*r) == ratio(*r) == -1 for r in rows)
        for label, fn in [('logpmf',hypergeom.logpmf),('pmf',hypergeom.pmf)]:
            t = perf_counter()
            y = fn(vals,2*n,n,n)
            dt = perf_counter()-t
            diff = np.diff(y)
            print(f'n={n:10} {label:6} {dt*1000:10.3f} ms in one vector call,',
                  int(sum(diff > 0)), 'reversed,', int(sum(diff == 0)), 'tied / 49')
    report('Adjacent comparisons at one billion per group',rows,ratio,odds,{'hand recurrence':ratio})


if __name__ == '__main__':
    main()
