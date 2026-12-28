"""Conservative interval execution of the restricted unsigned loop language.

The family is a product of closed intervals, one per immutable input word.
A failed proof is a compile-time refusal, never a license for unchecked code.
"""
from dataclasses import dataclass, replace
import ast
import textwrap

if __package__:
    from .compiler import Lower, emit_source
else:
    from compiler import Lower, emit_source

MAX = 2**32 - 1


class Unproved(ValueError):
    pass


def word(lo, hi):
    if type(lo) is not int or type(hi) is not int or not 0 <= lo <= hi <= MAX:
        raise Unproved(f'outside unsigned word [{lo}, {hi}]')
    return lo, hi


def union(xs):
    return min(x[0] for x in xs), max(x[1] for x in xs)


def select(array, interval):
    lo, hi = interval
    if hi >= len(array):
        raise Unproved(f'index {interval} into {len(array)} words')
    if lo == hi:
        return array[lo]
    return union(array[lo:hi+1])


def arithmetic(op, x, y, ordered=False):
    a, b = x
    c, d = y
    if op is ast.Add:
        return word(a+c, b+d)
    if op is ast.Sub:
        return word(max(0, a-d) if ordered else a-d, b-c)
    if op is ast.Mult:
        return word(a*c, b*d)
    if op in (ast.FloorDiv, ast.Mod):
        if c == 0:
            raise Unproved('possible zero divisor')
        if op is ast.FloorDiv:
            return a//d, b//c
        return 0, min(b, d-1)
    if op in (ast.LShift, ast.RShift):
        if d >= 32:
            raise Unproved('possible excessive shift')
        return word(a << c, b << d) if op is ast.LShift else (a >> d, b >> c)
    if op is ast.BitAnd:
        return 0, min(b, d)
    if op in (ast.BitOr, ast.BitXor):
        return 0, (1 << max(b, d).bit_length()) - 1
    raise Unproved('unhandled arithmetic')


def truth(op, x, y):
    a, b = x
    c, d = y
    if op is ast.Lt:
        return int(b < c), int(a < d)
    if op is ast.LtE:
        return int(b <= c), int(a <= d)
    if op is ast.Gt:
        return truth(ast.Lt, y, x)
    if op is ast.GtE:
        return truth(ast.LtE, y, x)
    if op is ast.Eq:
        return int(a == b == c == d), int(a <= d and c <= b)
    if op is ast.NotEq:
        lo, hi = truth(ast.Eq, x, y)
        return 1-hi, 1-lo
    raise Unproved('comparison')


class Env:
    def __init__(self, names, arrays=None, ge=frozenset()):
        self.names = names
        self.arrays = arrays or {}
        self.ge = ge

    def assign(self, key, x):
        self.names[key] = x
        self.ge = frozenset(pair for pair in self.ge if key not in pair)

    def branch(self, cond, yes):
        other = Env(self.names.copy(), self.arrays.copy(), self.ge)
        # Record the weak order implied by a branch. Forget it on rebinding.
        if isinstance(cond, ast.Compare):
            l, r = cond.left, cond.comparators[0]
            op = type(cond.ops[0])
            if isinstance(l, ast.Name) and isinstance(r, ast.Constant):
                lo, hi = other.names[l.id]
                k = r.value
                if not yes:
                    op = {ast.Lt: ast.GtE, ast.LtE: ast.Gt, ast.Gt: ast.LtE,
                          ast.GtE: ast.Lt, ast.Eq: ast.NotEq, ast.NotEq: ast.Eq}[op]
                if op in (ast.Lt, ast.LtE, ast.Eq):
                    hi = min(hi, k - int(op is ast.Lt))
                if op in (ast.Gt, ast.GtE, ast.Eq):
                    lo = max(lo, k + int(op is ast.Gt))
                other.names[l.id] = word(lo, hi)
            if isinstance(l, ast.Name) and isinstance(r, ast.Name):
                if op in (ast.Lt, ast.LtE, ast.Gt, ast.GtE):
                    pair = (l.id, r.id) if yes == (op in (ast.Gt, ast.GtE)) else (r.id, l.id)
                    other.ge = self.ge | {pair}
        return other


def join(x, y):
    if x is None or y is None:
        return y if x is None else x
    names = {k: union((x.names[k], y.names[k])) for k in x.names.keys() & y.names.keys()}
    arrays = {k: tuple(union(pair) for pair in zip(x.arrays[k], y.arrays[k], strict=True))
              for k in x.arrays.keys() & y.arrays.keys()}
    return Env(names, arrays, x.ge & y.ge)


class Analysis:
    def __init__(self, g, limits):
        self.g = g
        self.limits = limits
        self.lag = 0
        self.budget = 5_000_000
        self.rows = None
        self.facts = None

    def fact(self, op, x, y, result, ordered=False):
        if self.facts is not None:
            op = {'mult':'mul','floordiv':'div','mod':'rem','lshift':'shl','rshift':'shr',
                  'bitand':'band','bitor':'bor','bitxor':'xor','lte':'le','gte':'ge',
                  'noteq':'ne','min':'low','max':'high'}.get(op,op)
            if op in ('bor','xor'):
                op = f'(.{op} {max(x[1],y[1]).bit_length()})'
            else:
                op = '.'+op
            ordered = str(op=='.sub' and ordered).lower()
            self.facts.add(f'check {op} {x[0]} {x[1]} {y[0]} {y[1]} {ordered} {result}')
        return result

    def expr(self, n, env):
        def e(v):
            return self.expr(v, env)
        if isinstance(n, ast.Constant):
            return word(n.value, n.value)
        if isinstance(n, ast.Name):
            return env.names[n.id]
        if isinstance(n, ast.Subscript):
            index = e(n.slice)
            name = n.value.id
            if name == 'a':
                x = select(self.limits, index)
                self.reads.update(range(index[0], index[1]+1))
                if self.rows is not None:
                    self.rows[-1].add((0, index[0], index[1]+1))
                return x
            return select(env.arrays[name], index)
        if isinstance(n, ast.BinOp):
            l, r = n.left, n.right
            ordered = (isinstance(l, ast.Name) and isinstance(r, ast.Name)
                       and (l.id, r.id) in env.ge)
            x, y = e(l), e(r)
            return self.fact(type(n.op).__name__.lower(), x, y, arithmetic(type(n.op), x, y, ordered), ordered)
        if isinstance(n, ast.Compare):
            x, y = e(n.left), e(n.comparators[0])
            return self.fact(type(n.ops[0]).__name__.lower(), x, y, truth(type(n.ops[0]), x, y))
        if isinstance(n, ast.Call):
            x, y = map(e, n.args)
            if n.func.id == 'prior':
                if y[1] >= self.g.width:
                    raise Unproved('earlier column outside grid')
                if self.facts is not None:
                    self.facts.add(f'decide ({y[1]} < {self.g.width})')
                result = select(self.history, x)  # contains strictly earlier rows only
                self.lag = max(self.lag, len(self.history)-x[0])
                if self.rows is not None:
                    self.rows[-1].add((1, x[0], x[1]+1))
                return result
            f = {'min': min, 'max': max}[n.func.id]
            return self.fact(n.func.id, x, y, (f(x[0], y[0]), f(x[1], y[1])))
        raise Unproved(ast.dump(n))

    def block(self, items, env):
        for n in items:
            if env is None:
                break
            self.budget -= 1
            if self.budget < 0:
                raise Unproved('analysis budget')
            if isinstance(n, ast.Assign):
                dest, val = n.targets[0], n.value
                if isinstance(val, ast.BinOp) and isinstance(val.left, ast.List):
                    env.arrays[dest.id] = (self.expr(val.left.elts[0], env),) * val.right.value
                elif isinstance(dest, ast.Name):
                    env.assign(dest.id, self.expr(val, env))
                else:
                    key = dest.value.id
                    old = env.arrays[key]
                    index = self.expr(dest.slice, env)
                    select(old, index)
                    x = self.expr(val, env)
                    lo, hi = index
                    env.arrays[key] = tuple(v if j < lo or j > hi else
                                            x if lo == hi else union((x, v))
                                            for j, v in enumerate(old))
            elif isinstance(n, ast.If):
                lo, hi = self.expr(n.test, env)
                yes = self.block(n.body, env.branch(n.test, True)) if hi else None
                no = self.block(n.orelse, env.branch(n.test, False)) if not lo else None
                env = join(yes, no)
            elif isinstance(n, ast.For):
                args = [self.expr(arg, env) for arg in n.iter.args]
                if any(lo != hi for lo, hi in args):
                    raise Unproved('loop endpoints must be fixed for the family')
                for j in range(*(lo for lo, hi in args)):
                    env.assign(n.target.id, (j, j))
                    env = self.block(n.body, env)
                    if env is None:
                        break
            elif isinstance(n, ast.Return):
                self.outputs.append(self.expr(n.value, env))
                return None
            else:
                raise Unproved('unsupported statement')
        return env

    def group(self, body, first, stop):
        self.reads = set()
        self.history = []
        for t in range(self.g.steps):
            if self.rows is not None:
                self.rows.append(set())
            self.outputs = []
            env = Env({'i': (first, stop-1), 'c': (0, self.g.width-1), 't': (t, t)})
            if self.block(body, env) is not None or not self.outputs:
                raise Unproved('missing result')
            self.history.append(union(self.outputs))
        # Compress possible read indices into contiguous half-open runs.
        runs = []
        for j in sorted(self.reads):
            if runs and runs[-1][1] == j:
                runs[-1] = runs[-1][0], j+1
            else:
                runs.append((j, j+1))
        return tuple(runs), self.history[-1]


@dataclass(frozen=True)
class Family:
    source: str
    grid: object
    limits: tuple
    reads: tuple
    outputs: tuple

    def certificate(self):
        """One file. For large analyses use certificates() to bound Lean memory."""
        return next(self.certificates(None))

    def certificates(self, chunk=16384):
        """Replay the analyzer and distribute all obligations across Lean files."""
        if chunk is not None and (type(chunk) is not int or chunk<=0):
            raise ValueError('expected a positive chunk size')
        from pathlib import Path
        g = self.grid
        proof = [Path(__file__).with_name('Bounds.lean').read_text(), 'open WordBounds',
                 'set_option maxRecDepth 8192', 'set_option maxHeartbeats 8000000']
        a = Analysis(g, self.limits)
        a.facts = set()
        a.rows = []
        body = ast.parse(self.source).body[0].body
        batch = 1 if g.steps > 1 else g.cases
        for j,group in enumerate(self.reads):
            proof.append(f'def group{j} : List Span := {list(group)}')
            a.group(body,j*batch,(j+1)*batch)
            for t,row in enumerate(a.rows):
                for prior,lo,hi in row:
                    # Absolute input reads do not depend on the current row.
                    now = t if prior else 0
                    a.facts.add(f'reads {g.words} {now} {g.depth} group{j} '
                                f'({str(bool(prior)).lower()}, {lo}, {hi})')
            a.rows.clear()
        facts = sorted(a.facts)
        chunk = chunk or max(1,len(facts))
        for start in range(0,max(1,len(facts)),chunk):
            part = proof.copy()
            stop = min(start+chunk,len(facts))
            part.append(f'-- Obligations [{start}, {stop}) of {len(facts)}')
            for i in range(start,stop,64):
                items = ', '.join(facts[i:min(i+64,stop)])
                part.append(f'theorem bounds{i} : [{items}].all id = true := by decide +kernel')
            yield '\n'.join(part)+'\n'

    def row_dependencies(self):
        # The normal rolling buffer needs only the largest lag. For optional
        # full-history replay, retain possible reads on every reachable path.
        g = self.grid
        if g.cases*g.steps*g.width > 1 << 26:
            raise Unproved('row history exceeds 256 MiB')
        analysis = Analysis(g, self.limits)
        analysis.rows = []
        body = ast.parse(self.source).body[0].body
        for i in range(g.cases):
            analysis.group(body, i, i+1)
        return analysis.rows

    def emit(self, *, rows=False):
        cpu, metal = emit_source(self.source, self.grid)
        # Compile the checker and the dependency runs into the host translation unit.
        spans = [span for group in self.reads for span in group]
        offsets = [0]
        for group in self.reads:
            offsets.append(offsets[-1]+len(group))
        def numbers(xs):
            return ','.join(f'{v}u' for v in xs) or '0u'
        meta = f"""
static constexpr char shader[]=R"MSL({metal})MSL";
static constexpr bool HAS_SPLIT={"true" if "row_segments" in cpu else "false"};
static constexpr uint groups={len(self.reads)}u;
static constexpr uint boundsLo[]={{{numbers(a for a,b in self.limits)}}};
static constexpr uint boundsHi[]={{{numbers(b for a,b in self.limits)}}};
static constexpr uint offsets[]={{{numbers(offsets)}}};
static constexpr uint runs[]={{{numbers(v for span in spans for v in span)}}};
static bool accepts(const uint* a,size_t n){{
    if(n!=WORDS)return false;
    for(size_t i=0;i<n;i++)
        if(a[i]<boundsLo[i] || a[i]>boundsHi[i])return false;
    return true;
}}
static bool same_group(uint j,const uint* x,const uint* y){{
    for(uint k=offsets[j];k<offsets[j+1];k++)
        if(!std::equal(x+runs[2*k],x+runs[2*k+1],y+runs[2*k]))return false;
    return true;
}}
"""
        if rows:
            if self.grid.steps <= 1 or 'row_segments' not in cpu:
                raise Unproved('row reuse requires a segmented recurrence')
            offsets, reads = [0], []
            for deps in self.row_dependencies():
                reads.extend(sorted(deps))
                offsets.append(len(reads))
            meta += f"""
#define ISC_ROWS 1
static constexpr uint rowOffsets[]={{{numbers(offsets)}}};
static constexpr uint rowReads[]={{{numbers(v for dep in reads for v in dep)}}};
"""
        return cpu+meta, metal


def certify(source, grid, limits):
    """Compute a safe depth from scratch. The incoming depth is ignored."""
    src = textwrap.dedent(source)
    Lower(grid, False).emit(src)  # validate syntax and local scopes first
    body = ast.parse(src).body[0].body
    limits = tuple(word(lo, hi) for lo, hi in limits)
    if len(limits) != grid.words:
        raise Unproved('schema length')
    analysis = Analysis(grid, limits)
    batch = 1 if grid.steps > 1 else grid.cases
    parts = [analysis.group(body, i, i+batch) for i in range(0, grid.cases, batch)]
    result = replace(grid, depth=analysis.lag+1)
    return Family(src, result, limits, tuple(p[0] for p in parts), tuple(p[1] for p in parts))
