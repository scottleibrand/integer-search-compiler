"""Exact cross-checks for the signed product compiler. Standard library only."""
from fractions import Fraction as Q
from math import comb, factorial, inf, ldexp, nextafter
from random import Random

from products import ProductProgram
from views import Factored


def check(p, expected):
    assert p.exact() == expected, (p.common, p.terms)
    assert p.sign() == (expected > 0)-(expected < 0)
    try:
        f = float(expected)
    except OverflowError:
        f = -inf if expected < 0 else inf
    assert p.rounded().hex() == f.hex(), (p.rounded(), f)


def main():
    rng = Random(185)
    trial = ProductProgram('x**i / y**j - z**k * x + w')
    for _ in range(1200):
        i, j, k = (rng.randrange(-8, 9) for _ in range(3))
        x, y, z, w = [rng.choice([Q(rng.randrange(1, 400), rng.randrange(1, 400)),
                                  ldexp(1+rng.random(), rng.randrange(-1074, 1024)),
                                  rng.getrandbits(200)+1]) for _ in range(4)]
        check(trial(x=x, y=y, z=z, w=w, i=i, j=j, k=k),
              Q(x)**i/Q(y)**j - Q(z)**k*Q(x) + Q(w))

    mass = ProductProgram('comb(n,k)*comb(m,r-k) - comb(n,j)*comb(m,r-j)')
    ratios = ProductProgram('(comb(n,k)/comb(n,j))**t * factorial(j) / factorial(k)')
    for _ in range(1000):
        m, n = rng.randrange(250), rng.randrange(250)
        r = rng.randrange(n+m+1)
        k, j = [rng.randint(max(0, r-m), min(n, r)) for _ in range(2)]
        check(mass(n=n, k=k, m=m, r=r, j=j),
              Q(comb(n, k)*comb(m, r-k) - comb(n, j)*comb(m, r-j)))
        t = rng.randrange(-3, 4)
        check(ratios(n=n, k=k, j=j, t=t),
              Q(comb(n, k), comb(n, j))**t * factorial(j) / factorial(k))
    check(ProductProgram('comb(10000,5000)/comb(9000,4500)')(),
          Q(comb(10000, 5000), comb(9000, 4500)))
    p = ProductProgram('x/y - z')
    for value in [Q(1, 2**1075), Q(3, 2**1075), Q(1, 2**1074),
                  Q(2**53-1, 2**1075), Q(2**53+1, 2**53),
                  Q(2**1024-2**970), Q(2**1024-2**970-1),
                  Q(nextafter(1.0, inf)), Q(0.1)-Q(1, 10)]:
        check(p(x=value+1, y=1, z=1), value)
        check(p(x=1, y=1, z=value+1), -value)
        check(ProductProgram('v')(v=value), value)
    check(ProductProgram('a*b-c')(a=0.1, b=10, c=1), Q(1, 2**54))
    check(ProductProgram('a*b-c')(a=Q(1,10), b=10, c=1), Q())
    check(ProductProgram('a**n - b**m')(a=9, n=500, b=3, m=1000), Q())
    assert ProductProgram('9**500 - 3**1000')().decision() == (0, 0)
    assert ProductProgram('x-y')(x=2**128+1, y=2**128).decision() == (1, 192)
    assert ProductProgram('5**100000-2**232193')().decision() == (-1, 80)
    n = 10**12
    assert mass(n=n, m=n, r=n, k=n//2+1, j=n//2).sign() == -1
    check(ProductProgram('factorial(n)/factorial(n-2)')(n=n), Q(n*(n-1)))
    # A large endpoint with a moderately long gap must never expand n!.
    assert ProductProgram('factorial(n)/factorial(n-4200) - 1')(n=n).sign() == 1
    assert ProductProgram('x**n/y**n')(x=10**70+1,y=10**70,n=10**70).rounded() == 2.718281828459045
    check(ProductProgram('x/y**n')(x=Factored({2:n, 5:2}), y=2, n=n), Q(25))
    check(ProductProgram('x**n/y**n-x**n/y**n')(x=5, y=3, n=n), Q())
    assert ProductProgram('2**n-3**n')(n=n).sign() == -1
    assert ProductProgram('2**(-n)')(n=n).rounded() == 0.
    assert ProductProgram('-3**n')(n=n).rounded() == -inf
    # Huge and nearly equal products with a finite ratio.
    assert ProductProgram('x**n/y**n')(x=n+1, y=n, n=n).rounded() == 2.718281828457686
    # Cross-check all retained indices, including strict ties, descending and
    # constant cases, negative indices and mixtures of exponentials.
    increasing = ProductProgram('a**(2*k+1) * b**(-k) - c**(k-h)')
    for _ in range(200):
        a, b, c, h = [rng.randint(1, 9) for _ in range(4)]
        got = increasing.search('k', -12, 14, a=a, b=b, c=c, h=h)
        want = [k for k in range(-12, 14) if Q(a)**(2*k+1)/Q(b)**k > Q(c)**(k-h)]
        assert list(got.positive) == want
        assert got.steps <= 5
    mix = ProductProgram('2**k + 3**k - 1000')
    assert mix.search('k', 0, 100).positive == range(7, 100)
    reverse = ProductProgram('1000 - 2**k - 3**k')
    assert reverse.search('k', 0, 100).positive == range(7)
    assert ProductProgram('2**k-2**k').search('k',1,5).positive == range(0)
    threshold = ProductProgram('(501/500)**k*(499/500)**(n-k) - 1')
    got = threshold.search('k', 0, 832498446, n=832498445)
    assert got.positive == range(416665472, 832498446)
    assert 1 <= got.steps <= 33 and len(got.checks) == 3
    # The hint may be absent, far outside the domain or on the wrong side.
    from unittest.mock import patch
    for guess in [None, -(10**20), 10**30, 416665471, 416665473]:
        with patch('products._hint', return_value=guess):
            retry = threshold.search('k', 0, 832498446, n=832498445)
            assert retry.positive == got.positive
            assert retry.steps <= 33 and len(retry.checks) == 3
    for source in ['2**(k*k)', 'k*2**k', 'factorial(k)', 'comb(10,k)', '2**k+4**k-3**k']:
        try:
            ProductProgram(source).search('k',1,8)
        except ValueError:
            continue
        raise AssertionError(source)
    print('200 exhaustive threshold checks, mixtures, exact cutoff and 5 rejections passed')

    bad = [('factorial(i)/factorial(i)', dict(i=-1)), ('comb(n,k)**0', dict(n=2,k=3)),
           ('x/x', dict(x=0)), ('x', dict(x=inf)), ('x', dict(x=float('nan'))),
           ('x', dict(x=-1)), ('x', dict(x=True)), ('x', dict(x=1,y=2)),
           ('x**i', dict(x=2,i=0.5)), ('1.2', {}), ('1//2', {}), ('a.b', {}),
           ('__import__("sys")', {}), ('x**f()', {}), ('x / (y + z)', {})]
    for source, values in bad:
        try:
            ProductProgram(source)(**values)
        except ValueError:
            continue
        raise AssertionError(source)
    print('Product programs passed 3,200 randomized exact/sign/rounding checks, '
          'boundary and large cases, and 15 rejections')


if __name__ == '__main__':
    main()
