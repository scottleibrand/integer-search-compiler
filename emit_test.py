"""Tests for isc/emit.py. Lean checks run when Lean is on PATH, or always with --lean."""
import ast
from pathlib import Path
import random
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import textwrap

from isc import emit

assert __debug__
here = Path(__file__).resolve().parent
LOOP = '''
def f(n, a, b, k):
    for i in range(n):
        if a*i + b >= k:
            return i
    return n
'''


def one(source, **kw):
    new, good, bad = emit.rewrite(textwrap.dedent(source), **kw)
    return new, good, bad


def accepted():
    """Different spellings of the same few computations."""
    out = []
    for change in [('>=', '>'), ('>=', '<'), ('>=', '<='), ('range(n)', 'range(b, n+1)'), ('range(n)', 'range(0, n, 1)'),
                   ('return n', 'return -1'), ('return n', 'return None'), ('    return n\n', ''),
                   ('return n', 'return 2*k - n'), ('a*i + b', 'b - i'), ('a*i + b', '3*i'), ('a*i + b', '(a-b)*(i+k)'),
                   ('a*i + b', '-i'), ('a*i + b', 'b'), ('a*i + b >= k', 'k + i <= a*i - -b'), ('a*i + b', '--i'),
                   ('a, b, k', 'a, b, /, *, k'), ('n, a', 'n: int, a')]:
        assert change[0] in LOOP, change
        out.append(LOOP.replace(*change))
    out += ['''
def f(lo, hi, a, k):
    """Doc."""
    base = lo - 1
    i = base + 1
    while hi >= i:
        x = a*i
        x = x + i
        if x > k:
            return i
        i = 1 + i
    return "none"
''', '''
def f(n, a):
    t = a
    for j in range(a, n):
        step = 2*j
        t = step - a + t
    return t
''', '''
def f(n, a, b):
    return sum([a*i + b for i in range(n)])
''', '''
def f(n):
    return sum(i for i in range(1, n+1))
''', '''
def f(n, c):
    return sum(c for _ in range(n))
''', '''
def f(xs, ys, k):
    return sum(x - y < k for x in xs for y in ys)
''', '''
def f(xs, k):
    c = 0
    for u in xs:
        for v in xs:
            if 2*u >= k - v:
                c += 1
    return c
''', '''
def f(first, ordered, n):
    return sum(1 for p in first for q in ordered if n*p + 3 <= -q)
''', '''
class C:
    @staticmethod
    def f(first, n, a):
        for i in range(n):
            if a*i > first:  # comment
                return i
        return first
''']
    loops = []
    for source in out:
        for int_only in (False, True):
            new, good, bad = one(source, int_only=int_only)
            assert len(good) == 1 and not bad, (source, bad)
            emit.compare(ast.parse(textwrap.dedent(source)).body[0] if 'class' not in source else
                         ast.parse(source).body[0].body[0], good[0].loop, 3000, 9)
        loops.append(good[0].loop)
    return loops


def refused():
    """Each differs from a supported loop in a way that changes its meaning or leaves the model."""
    cases = [LOOP.replace(*c) for c in [
        ('range(n)', 'range(0, n, 2)'), ('>=', '=='), ('a*i', 'a*i*i'), ('return i', 'return i+1'), ('a*i', 'a[i]'),
        ('return n', 'return i'), ('return n', 'return g(n)'), ('return n', 'raise ValueError'), ('range(n)', 'n'),
        ('    return n', '    else:\n        return 3\n    return n'), ('a*i', 'a/i'), ('b >=', '1.5 >='),
        ('b >=', 'g >='), ('b >=', 'True >='), ('n, a', 'n: float, a'), ('for i', 'for n'),
        ('        if', '        b = b + 1\n        if'), ('def f', 'async def f'),
        ('    for', '    range = list\n    for'), ('n, a, b', 'n, a, b, range'), ('n, a, b', 'n, a, b, type'),
        ('b, k', 'b, k, *type'), ('b, k', 'b, k, **max')]]
    cases += ['from x import *\n'+LOOP, 'range = g\n'+LOOP, 'def h():\n    global max\n    max = g\n'+LOOP,
              'def outer(max):\n'+textwrap.indent(LOOP, '    ')]
    cases += ['''
def f(n):
    t = 0
    for i in range(n):
        t = i
        t += 3
    return t
''', '''
def f(xs, ys, k):
    c = 0
    for c in xs:
        for y in ys:
            if c + y <= k:
                c += 1
    return c
''', '''
def f(xs, ys, bisect_right):
    return sum(1 for x in xs for y in ys if x + y <= bisect_right)
''', '''
def f():
    return sum(i for i in range(1000000000))
''', '''
def f(n):
    return sum(i for i in range(n*1000000000))
''', '''
def f(n, a):
    t = 0
    for i in range(n):
        t = t + t + i
    return t
''', '''
def f(n, a):
    x = 0
    for i in range(n):
        y = x
        x = i
        if y > a:
            return i
    return n
''', '''
def f(n, a):
    i = 0
    while i < n:
        i += 1
        if i > a:
            return i
    return n
''', '''
def f(n, a):
    i = 0
    while i < n:
        if i > a:
            return i
        n = n - 1
        i += 1
    return n
''', '''
def f(n, a):
    i = 0
    while i != n:
        if i > a:
            return i
        i += 1
    return n
''', '''
def f(n, a):
    i = 0
    while i < n:
        if i > a:
            return i
        i += True
    return n
''', '''
def f(n):
    s = 0
    m = s
    for i in range(n):
        m = i
        s += m
    return m
''', '''
def f(xs, ys, k):
    return sum(1 for x in xs for y in ys if x + 2*y <= k)
''', '''
def f(xs, k):
    return sum(1 for x in xs for y in x if x + y <= k)
''', '''
def f(xs, ys):
    return sum(1 for x in xs for y in ys if x + y <= xs)
''', '''
def f(xs, ys, k):
    return sum(2 for x in xs for y in ys if x + y <= k)
''', '''
def f(n):
    return sum((i for i in range(n)), 5)
''', '''
def f(n):
    return sum(i for i in range(n) if i > 3)
''']
    reduction = 'def f(n):\n    return sum(i for i in range(n))\n'
    cases += [
        'sum = lambda xs: 42\n' + reduction,
        'def outer(sum):\n' + textwrap.indent(reduction, '    '),
        'def g(a=(range := lambda n: [7])): pass\n' + reduction,
        'class C:\n    def f(self, __n):\n        _C__n = 3\n        return sum(i for i in range(__n))\n',
        reduction.replace('f(n)', 'f(n, sum)'),
        reduction + '    pass\n',
        'def f(xs, ys):\n    z = xs-xs\n    return sum(x<y for x in xs for y in ys)\n',
        'def f(xs, ys):\n    return sum(x+xs-xs<y for x in xs for y in ys)\n',
        'def f(n):\n    z = n\n' + '    z = z+z\n'*40 + '    return sum(z*i for i in range(n))\n',
    ]
    if sys.version_info >= (3, 12):
        cases += [
            reduction.replace('f(n)', 'f[type](n)'),
            reduction.replace('f(n)', 'f[max](n)'),
            'class C[max]:\n' + textwrap.indent(reduction.replace('f(n)', 'f(self, n)'), '    '),
            'def outer[max]():\n' + textwrap.indent(reduction, '    '),
        ]
        assert one(reduction.replace('f(n)', 'f[T](n)'))[1]
    for source in cases:
        new, good, bad = one(source)
        assert not good and new == textwrap.dedent(source), (source, new)
        assert not any('failed its own test' in b['reason'] for b in bad), (source, bad)
    new, good, bad = one(LOOP.replace('range(n)', 'range(0, n, 2)'))
    assert bad == [dict(function='f', line=3, reason='range step is not 1')]


def fallback():
    """The default output keeps the original behavior for every other type."""
    space, old = {}, {}
    exec(one(LOOP)[0], space)
    exec(LOOP, old)
    for args in [(10, .5, 0, 2), (True, 1, 0, 0), (10, 1, 0, 2.5), (10, 1, True, 5)]:
        assert space['f'](*args) == old['f'](*args) and type(space['f'](*args)) is type(old['f'](*args))
    exec(one(LOOP.replace('return n', 'return a - a'))[0], space)
    assert space['f'](0, float('inf'), 0, 0) != 0     # inf - inf, not a cancelled 0
    exec(one(LOOP)[0], space)
    for f in (space['f'], old['f']):
        try:
            f(2.5, 1, 1, 1)
        except TypeError:
            pass
        else:
            raise AssertionError('expected TypeError')
    assert space['f'](10**40, 3, 0, 10**30) == -(-10**30//3)
    space = {}
    exec(one('def g(xs, ys, k):\n    return sum(1 for x in xs for y in ys if x+y <= k)\n')[0], space)
    assert space['g'](iter([1, 2]), [1, 2], 3) == 3 and space['g']([1.5], (1, 2), 3) == 1


    # A metaclass can impersonate list under equality and trick a membership
    # test into consuming a one-shot iterator before invoking the original.
    class Pretend(type):
        def __eq__(self, other):
            return True

    class Once(metaclass=Pretend):
        def __init__(self):
            self.values = iter([1, 2])

        def __iter__(self):
            return self.values

    assert space['g'](Once(), [1, 2], 3) == 3


def fuzz(rounds=400, seed=41):
    """Random bounds, coefficients and comparisons. rewrite() compares every accepted loop."""
    rng = random.Random(seed)
    def e(names, depth=2):
        if not depth or rng.random() < .3:
            return rng.choice(names+[str(rng.randint(0, 3))])
        return f'({e(names, depth-1)} {rng.choice("+-*")} {e(names, depth-1)})'
    loops = []
    for _ in range(rounds):
        p = ['n', 'a', 'b']
        head = f'def f(n, a, b):\n    for i in range({e(p, 1)}, {e(p, 1)}):\n'
        source = (head+f'        if {e(p+["i"])} {rng.choice(["<", "<=", ">", ">="])} {e(p+["i"])}:\n            return i\n    return {e(p, 1)}\n'
                  if rng.random() < .6 else
                  head.replace('    for', f'    t = {e(p, 1)}\n    for')+f'        t += {e(p+["i"])}\n    return t\n')
        new, good, bad = one(source)
        assert good or 'power above one' in bad[0]['reason'], (source, bad)
        loops += [g.loop for g in good]
    assert len(loops) > rounds*.8
    return loops


def patches():
    """A diff applies cleanly, and only touches the function."""
    source = '# é\nimport os\n\n@staticmethod\n'+LOOP.strip()+'\n\n\nX = 1  # keep'
    new, good, _ = one(source)
    assert new.startswith('# é\nimport os\n') and new.endswith('X = 1  # keep')
    with TemporaryDirectory() as d:
        (Path(d)/'m.py').write_text(source, encoding='utf-8')
        subprocess.run(['git', 'apply', '-'], cwd=d, input=emit.diff(source, new, 'm.py').encode(), check=True)
        assert (Path(d)/'m.py').read_text(encoding='utf-8') == new
        assert not one(new)[1]     # already rewritten
        (Path(d)/'m.py').write_text(source, encoding='utf-8')
        run = subprocess.run([sys.executable, '-m', 'isc', 'emit', str(Path(d)/'m.py')], cwd=here,
                             capture_output=True, text=True, encoding='utf-8')
        assert run.returncode == 0 and run.stdout.startswith('@staticmethod\ndef f'), run
        path = Path(d)/'m.py'
        collision = subprocess.run([sys.executable, '-m', 'isc', 'emit', str(path),
                                    '--export', str(path)], cwd=here, capture_output=True)
        assert collision.returncode and not collision.stdout and path.read_bytes() == source.encode()
    for odd in ('\x0c\n', 'S = "\u2028"\n', '# \x85\n'):      # not line breaks to Python
        new, good, bad = one(odd+LOOP)
        assert len(good) == 1 and new.startswith(odd+'\ndef f'), bad
        assert emit.diff(odd+LOOP, new, 'm.py').count('\n-') == 0     # nothing removed
    twice = ''.join(f'if A{k}:\n    def f(n):\n        return sum({k}*i for i in range(n))\n' for k in (2, 3))
    new, good, _ = one(twice)
    assert [f'{k}*i' in part for k, part in zip((2, 3), emit.functions(new, good).split('\n\n\n'))] == [True, True]
    source = 'def f(n): return sum(i for i in range(n))\n'
    assert 'shares a line' in one(source)[2][0]['reason']
    # The parameter cancels in the formula but would break the type guard.
    reserved = 'def h(ａｎｄ):\n    t = ａｎｄ - ａｎｄ\n    return sum(t + i for i in range(3))\n'
    new, good, bad = one(reserved + LOOP)
    assert new.startswith(reserved) and [r.function for r in good] == ['f']
    assert len(bad) == 1 and bad[0]['function'] == 'h' and 'keyword' in bad[0]['reason']


def binding():
    """A stale model or a lossy AST translation must never certify an edit."""
    cases = [LOOP, 'def f(n):\n    return sum(i for i in range(n))\n',
             'def f(xs, ys):\n    return sum(x+y <= 0 for x in xs for y in ys)\n']
    for source in cases:
        for int_only in (False, True):
            for field in ('lines', 'setup', 'answer'):
                loop = one(source, int_only=int_only)[1][0].loop
                if field == 'answer':
                    loop.answer += ' + 1'
                else:
                    getattr(loop, field)[-1] += ' + 1'
                try:
                    emit.certificate([loop])
                except RuntimeError as why:
                    assert 'differs' in str(why)
                else:
                    raise AssertionError(f'proof ignored changed {field}')
    for expression in ('n < 5 < 6', 'n > 0 or n < -1', 'max(0, n, n*n - 123456)',
                       '+n', '0 * (1 // (n - 123456))', '1 // n if n+1 > 0 else 0',
                       '0 if n > 0 else 1 // n', 'n // 0'):
        try:
            emit.lean(expression, {'n': 'p0'})
        except RuntimeError:
            pass
        else:
            raise AssertionError(expression)


def wrong():
    """Damaged rewrites must fail the comparison, and Lean must reject them too."""
    for source, field, old, new in [
            (LOOP, 'value', '//', '+'), (LOOP, 'value', 'max(0,', 'max(1,'), (LOOP.replace('return n', 'return -1'), 'test', '<', '<='),
            ('def f(n, a):\n    return sum(a*i for i in range(n))\n', 'result', '- 1', '+ 1'),
            ('def f(xs, ys, k):\n    return sum(1 for x in xs for y in ys if x+y <= k)\n', 'bound', 'k - x', 'k - x - 1')]:
        loop = one(source)[1][0].loop
        text = getattr(loop, field)
        assert old in text, text
        bad = text.replace(old, new)
        setattr(loop, field, bad)
        loop.setup, loop.answer = [x.replace(text, bad) for x in loop.setup], loop.answer.replace(text, bad)
        loop.lines = [x.replace(text, bad) for x in loop.lines]
        try:
            emit.compare(ast.parse(source.strip()).body[0], loop)
        except AssertionError:
            pass
        else:
            raise AssertionError('comparison missed a wrong rewrite')
        yield loop


def large_ranges(lean_available):
    source = """
def total():
    return sum([i for i in range(1000000000)])

def threshold(a, k, miss):
    for i in range(-5, 100000000000000000000):
        z = a*i
        if z >= k:
            return i
    return miss

def accumulate(n, a):
    t = a
    i = -7
    while 1000000000*n >= i:
        z = (a-1)*i
        t += z + 3
        i += 1
    return t

def last():
    i = 1
    while i <= 1000000000:
        if i > 999999999:
            return i
        i += 1
    return -1
"""
    assert [g.function for g in one(source)[1]] == ['accumulate']
    # Force the independent probe even at small sizes, then compare to real loops.
    small = source.replace('100000000000000000000', '22').replace('1000000000', '20').replace('999999999', '19')
    for fn in ast.parse(small).body:
        loop = emit.convert(fn)
        actual, _ = emit.callables(fn, loop)
        probe = emit.range_probe(fn, loop)
        for i in range(-5, 6):
            args = [i, i+3, 'miss'][:len(fn.args.args)]
            assert emit.probe_answer(loop.kind, *probe(*args)) == actual(*args)
    fn = ast.parse(source).body[-1]
    loop = emit.convert(fn)
    loop.answer = '-1'
    try:
        emit.compare(fn, loop, proof_pending=True)
    except AssertionError:
        pass
    else:
        raise AssertionError('last hit was missed')
    with TemporaryDirectory() as d:
        path = Path(d)/'big.py'
        path.write_text(source)
        cmd = [sys.executable, '-m', 'isc', 'emit', str(path), '--prove', '--export', str(path.with_suffix('.lean'))]
        r = subprocess.run(cmd, cwd=here, env={'PATH': d}, capture_output=True, timeout=20)
        assert r.returncode and not r.stdout and b'Lean missing' in r.stderr and not path.with_suffix('.lean').exists(), r
        if not lean_available:
            return
        r = subprocess.run(cmd, cwd=here, capture_output=True, timeout=60)
        assert not r.returncode and b'large-range probes' in r.stderr, r
        space = {}
        exec(r.stdout, space)
        assert space['total']() == 499999999500000000
        assert space['last']() == 10**9
        assert space['threshold'](1, 10**20-1, None) == 10**20-1
        assert space['threshold'](1, 10**20, 'missing') == 'missing'
        assert space['threshold'](-2, 10, None) == -5
        assert space['threshold'](0, 1, None) is None
        assert space['accumulate'](1, 1) == 1 + 3*(10**9 + 8)
        assert space['accumulate'](-1, 2) == 2


def main():
    loops = accepted()
    refused()
    fallback()
    patches()
    binding()
    large_ranges(shutil.which("lean"))
    random_loops = fuzz()
    damaged = list(wrong())
    if not {'--lean', '--prove-all'}.intersection(sys.argv) and not shutil.which('lean'):
        print(f'{len(loops)+len(random_loops)} rewrites compared, refusals and fallbacks passed. Lean skipped')
        return
    checked = loops + (random_loops if '--prove-all' in sys.argv else random_loops[:60])
    for i in range(0, len(checked), 100):
        emit.prove(checked[i:i+100])
    for loop in damaged:
        try:
            emit.prove([loop])
        except RuntimeError as why:
            assert 'rejected' in str(why)
        else:
            raise AssertionError('Lean accepted a wrong rewrite')
    print(f'{len(loops)+len(random_loops)} rewrites compared, {len(checked)} proved, {len(damaged)} wrong ones rejected')


if __name__ == '__main__':
    main()
