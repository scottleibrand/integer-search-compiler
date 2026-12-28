"""Compile signed sums of positive products with exact-real semantics."""
import ast
import math
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

from views import Factored


def _compile(source):
    """Emit one evaluator for the integer indices and a flat list of products."""
    names, integers, terms = {}, set(), []

    def index(t):
        if isinstance(t, ast.Constant) and type(t.value) is int:
            return str(t.value)
        if isinstance(t, ast.Name):
            integers.add(t.id)
            return f'a[{names.setdefault(t.id, len(names))}]'
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            return f'(-{index(t.operand)})'
        if isinstance(t, ast.BinOp):
            op = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*'}.get(type(t.op))
            if op:
                return f'({index(t.left)}{op}{index(t.right)})'
        raise ValueError('index must be integer arithmetic using +, - or *')

    def product(t, e, out):
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, (ast.Mult, ast.Div)):
                product(t.left, e, out)
                product(t.right, e if isinstance(t.op, ast.Mult) else f'-({e})', out)
                return
            if isinstance(t.op, ast.Pow):
                product(t.left, f'({e}*{index(t.right)})', out)
                return
        if isinstance(t, ast.Name):
            out.append(f'(0,a[{names.setdefault(t.id, len(names))}],{e})')
        elif isinstance(t, ast.Constant) and type(t.value) is int and t.value > 0:
            out.append(f'(0,{t.value},{e})')
        elif isinstance(t, ast.Call) and isinstance(t.func, ast.Name) and not t.keywords:
            if t.func.id == 'factorial' and len(t.args) == 1:
                out.append(f'(1,{index(t.args[0])},{e})')
            elif t.func.id == 'comb' and len(t.args) == 2:
                out.append(f'(2,({index(t.args[0])},{index(t.args[1])}),{e})')
            else:
                raise ValueError('expected factorial(n) or comb(n,k)')
        else:
            raise ValueError('expected a product of positive factors')

    def visit(t, sign):
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            visit(t.operand, -sign)
        elif isinstance(t, ast.BinOp) and isinstance(t.op, (ast.Add, ast.Sub)):
            visit(t.left, sign)
            visit(t.right, sign if isinstance(t.op, ast.Add) else -sign)
        else:
            out = []
            product(t, '1', out)
            terms.append(f'({sign},({",".join(out)},))')

    visit(ast.parse(source, mode='eval').body, 1)
    # Only integer literals, positional slots and the operators above reach eval.
    code = 'lambda a: (' + ','.join(terms) + ',)'
    return tuple(names), integers, eval(code, {'__builtins__': {}})


def _split(x, e, powers):
    if type(x) is Factored:
        for p, k in x.powers:
            powers[p] += e*k
        return
    if type(x) not in (int, float, Fraction) or x <= 0 or x == math.inf:
        raise ValueError('expected positive, finite int, float, Fraction or Factored')
    if type(x) is not int:
        if type(x) is float and not math.isfinite(x):
            raise ValueError('non-finite float')
        n, d = x.as_integer_ratio()
        _split(n, e, powers)
        _split(d, -e, powers)
        return
    # Cheap for arbitrary dyadics. Keep large odd bases opaque.
    if x & 1 == 0:
        k = (x & -x).bit_length()-1
        powers[2] += k*e
        x >>= k
    if x > 1:
        powers[x] += e


def _collect(rows):
    """Sweep factorial endpoints together. Pay only for differing short ranges."""
    terms = []
    choose_work = 0
    for sign, items in rows:
        powers, ends = defaultdict(int), defaultdict(int)
        for kind, x, e in items:
            if kind == 0:
                _split(x, e, powers)
            elif kind == 1:
                if x < 0:
                    raise ValueError('negative factorial')
                ends[x] += e
            else:
                n, k = x
                if not 0 <= k <= n:
                    raise ValueError('comb requires 0 <= k <= n')
                choose_work += min(k, n-k)
                ends[n] += e
                ends[k] -= e
                ends[n-k] -= e
        terms.append((sign, powers, ends))

    points = sorted({n for _, _, ends in terms for n in ends if n > 1}, reverse=True)
    active = [0]*len(rows)
    segments = []
    for hi, lo in zip(points, points[1:]+[1]):
        for i, (_, _, ends) in enumerate(terms):
            active[i] += ends.get(hi, 0)
        if not any(active):
            continue
        # Ranges common to every term can stay symbolic until a value is requested.
        if (choose_work and hi-lo > max(4096, choose_work//2)
                and (len(rows) == 1 or min(active) != max(active))
                and not any(kind == 1 for _, items in rows for kind, _, _ in items)):
            # Avoid a long Python product for isolated central binomials.
            for (_, powers, _), (_, items) in zip(terms, rows):
                for kind, x, e in items:
                    if kind:
                        powers[(kind, x)] += e
            break
        segments.append(((3, (lo, hi)), active.copy()))
    else:
        for key, exponents in segments:
            for (_, powers, _), e in zip(terms, exponents):
                if e:
                    powers[key] += e

    keys = set().union(*(p.keys() for _, p, _ in terms))
    common = {x: min(p[x] for _, p, _ in terms) for x in keys}
    rest = [(s, {x: p[x]-e for x, e in common.items() if p[x] != e})
            for s, p, _ in terms]
    return {x: e for x, e in common.items() if e}, rest


def _base(key):
    if type(key) is int:
        return key
    kind, x = key
    if kind == 1:
        return math.factorial(x)
    if kind == 2:
        return math.comb(*x)
    lo, hi = x
    if lo == 1 and hi > 64:
        return math.factorial(hi)
    return math.prod(range(lo+1, hi+1))


def _compress(lo, hi, shift, bits):
    """Enclose a positive integer in [lo,hi]*2**shift, rounding outwards."""
    drop = hi.bit_length()-bits
    if drop <= 0:
        return lo, hi, shift
    return lo >> drop, -(-hi >> drop), shift+drop


def _mul(a, b, bits):
    return _compress(a[0]*b[0], a[1]*b[1], a[2]+b[2], bits)


@lru_cache(maxsize=4096)
def _power(x, n, bits):
    if x == 2:
        return 1, 1, n
    base = _compress(x, x, 0, bits)
    out = (1, 1, 0)
    while n:
        if n & 1:
            out = _mul(out, base, bits)
        n >>= 1
        if n:
            base = _mul(base, base, bits)
    return out


def _bound(powers, bits):
    out = (1, 1, 0)
    for key, e in powers.items():
        x = _base(key)
        if x.bit_length() > 4096 or e == 1:
            b = _power.__wrapped__(x, e, bits)
        else:
            b = _power(x, e, bits)
        out = _mul(out, b, bits)
    return out


def _sum(terms, bits):
    items = [(sign, *_bound(p, bits)) for sign, p in terms]
    # Align by leading bit. A bare 2**n carries just one significant bit.
    scale = max(0, max(e+hi.bit_length() for _, _, hi, e in items)-bits)
    low = high = 0
    for sign, lo, hi, e in items:
        if sign < 0:
            lo, hi = -hi, -lo
        if scale < e:
            low += lo << (e-scale)
            high += hi << (e-scale)
        else:
            low += lo >> (scale-e)
            high -= -hi >> (scale-e)
    return low, high, scale


def _ratio(n, d, shift):
    """One binary64 rounding on CPython, including subnormals and signed zero."""
    if not n:
        return 0.0
    top = abs(n).bit_length()-d.bit_length()+shift
    if top < -1075:
        return -0.0 if n < 0 else 0.0
    if top > 1024:
        return -math.inf if n < 0 else math.inf
    try:
        return (n << max(shift, 0))/(d << max(-shift, 0))
    except OverflowError:
        return -math.inf if n < 0 else math.inf


def _whole(powers):
    return math.prod(_base(x)**e for x, e in powers.items())


class ProductPlan:
    """Common signed powers times a signed sum of integer products."""
    def __init__(self, rows):
        self.common, self.terms = _collect(rows)

    def _residual(self):
        return sum(s*_whole(p) for s, p in self.terms)

    def _ratio(self):
        return ({x: e for x, e in self.common.items() if e > 0},
                {x: -e for x, e in self.common.items() if e < 0})

    def exact(self):
        value = self._residual()
        if value == 0:
            return Fraction()
        n, d = self._ratio()
        return Fraction(value*_whole(n), _whole(d))

    def _precisions(self):
        yield 80
        # Loss in repeated squaring grows with the exponent, even for a
        # well-conditioned final ratio. Reserve extra guard bits if needed.
        width = max((abs(e).bit_length() for p in [self.common, *(p for _, p in self.terms)]
                     for e in p.values()), default=0)
        yield max(192, width + 96)

    def decision(self):
        """Sign and the precision used. Zero bits denotes exact fallback."""
        for bits in self._precisions():
            lo, hi, _ = _sum(self.terms, bits)
            if lo > 0 or hi < 0 or lo == hi == 0:
                return (lo > 0)-(hi < 0), bits
        z = self._residual()
        return (z > 0)-(z < 0), 0

    def sign(self):
        return self.decision()[0]

    def certificate(self):
        """Lean proof for the residual integer comparison, including ties."""
        from pathlib import Path

        def factors(powers):
            data = []
            # Lean uses a right fold. Match the order of the Python left fold.
            for key, e in reversed(powers.items()):
                bits = ','.join('true' if b == '1' else 'false' for b in bin(e)[:1:-1])
                data.append(f'({hex(_base(key))},[{bits}])')
            return '[' + ','.join(data) + ']'

        def side(s):
            return '[' + ','.join(factors(p) for sign, p in self.terms if s == sign) + ']'

        sign, bits = self.decision()
        relation = {0: '=', 1: '<', -1: '>'}[sign]
        source = Path(__file__).with_name('Products.lean').read_text()
        source += f"""
open Products
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
def negativeTerms : Side := {side(-1)}
def positiveTerms : Side := {side(1)}
theorem result : total negativeTerms {relation} total positiveTerms := by
"""
        if bits:
            scale = _sum(self.terms, bits)[2]
            if sign == 0:
                source += f'  apply agreed {bits} {scale} <;> decide +kernel\n'
            else:
                if sign < 0:
                    source += '  change total positiveTerms < total negativeTerms\n'
                source += f'  apply separated {bits} {scale}\n  decide +kernel\n'
        else:
            source += '  decide +kernel\n'
        return source + '#print axioms result\n'

    def rounded(self):
        n, d = self._ratio()
        for bits in self._precisions():
            lo, hi, scale = _sum(self.terms, bits)
            if lo == hi == 0:
                return 0.0
            a, b, e = _bound(n, bits)
            c, f, g = _bound(d, bits)
            if c == 0:
                continue
            low = _ratio(lo*(a if lo >= 0 else b), f if lo >= 0 else c, scale+e-g)
            high = _ratio(hi*(b if hi >= 0 else a), c if hi >= 0 else f, scale+e-g)
            if low.hex() == high.hex():
                return low
        z = self.exact()
        return _ratio(z.numerator, z.denominator, 0)


class ProductProgram:
    """Compile once and bind many inputs. All operators have exact semantics."""
    def __init__(self, source):
        self.names, self.integers, self._run = _compile(source)

    def __call__(self, **values):
        if values.keys() != set(self.names):
            raise ValueError(f'expected exactly {self.names}')
        if any(type(values[k]) is not int for k in self.integers):
            raise ValueError('integer indices required')
        return ProductPlan(self._run(tuple(values[k] for k in self.names)))

    def search(self, variable, start, stop, **fixed):
        """Find all strictly positive indices in [start, stop) by checked probes and bisection.

        The free variable must occur only in affine exponents. Every positive
        term must grow at least as fast as every negative term or vice versa.
        """
        if variable in fixed or variable not in self.integers:
            raise ValueError('choose a free integer exponent variable')
        if type(start) is not int or type(stop) is not int or stop <= start:
            raise ValueError('expected a nonempty integer range')

        def evaluate(k):
            return self(**fixed, **{variable: k})

        initial = evaluate(start)  # Validate all inputs, including cancelled factors.
        rows = self._run(tuple(_Slope(1) if k == variable else fixed[k] for k in self.names))
        groups = {1: [], -1: []}
        for sign, items in rows:
            factors = []
            for kind, x, e in items:
                if isinstance(x, _Slope) or (kind == 2 and any(isinstance(t, _Slope) for t in x)):
                    raise ValueError('bases and factorial endpoints must be fixed')
                if isinstance(e, _Slope):
                    factors.append((kind, x, e.rate))
            groups[sign].append((sign, factors))
        rates = [ProductPlan([a, b]) for a in groups[1] for b in groups[-1]]
        directions = {p.sign() for p in rates}
        if {-1, 1} <= directions:
            raise ValueError('term growth rates interleave')
        rising = -1 not in directions
        left, right = start, stop
        steps = 0
        edges = {}

        def probe(k):
            nonlocal steps, left, right
            plan = evaluate(k)
            steps += 1
            if (plan.sign() > 0) == rising:
                right = k
                edges[True] = plan
            else:
                left = k+1
                edges[False] = plan

        # A log estimate is only a pivot. Even a wildly wrong one is safe.
        if stop-start >= 64 and len(rows) == 2 and len(rates) == 1:
            guess = _hint(initial, rates[0], start)
            if guess is not None:
                pivot = max(start, min(stop-1, guess))
                for _ in range(3):
                    if not left <= pivot < right:
                        break
                    probe(pivot)
                    pivot += -1 if right == pivot else 1
        while left < right:
            probe((left+right)//2)
        answer = range(left, stop) if rising else range(start, left)
        # A retained probe is the latest endpoint on its side of the boundary.
        for k, side in ((left-1, False), (left, True)):
            if start <= k < stop:
                edge = edges[side]
                if (edge.sign() > 0) != (k in answer):
                    raise ArithmeticError('bad boundary')
                rates.append(edge)
        return Threshold(answer, steps, rates)


def _hint(initial, rate, start):
    def log_ratio(plan):
        return math.fsum(s*e*math.log(x) for s, powers in plan.terms for x, e in powers.items())

    if any(type(x) is not int for plan in (initial, rate) for _, p in plan.terms for x in p):
        return None
    try:
        return start + math.floor(-log_ratio(initial)/log_ratio(rate))
    except (OverflowError, ZeroDivisionError, ValueError):
        return None


class _Slope:
    """Propagate a formal slope through index arithmetic. Reject nonlinear terms."""
    def __init__(self, rate):
        self.rate = rate

    def __neg__(self):
        return _Slope(-self.rate)

    def __add__(self, other):
        return _Slope(self.rate + (other.rate if isinstance(other, _Slope) else 0))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, _Slope):
            raise ValueError('nonlinear exponent')
        return _Slope(self.rate*other)

    __rmul__ = __mul__


class Threshold:
    def __init__(self, positive, steps, checks):
        self.positive = positive
        self.steps = steps
        self.checks = checks

    def certificates(self):
        for check in self.checks:
            yield check.certificate()
