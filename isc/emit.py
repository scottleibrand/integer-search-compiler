"""Rewrite a supported integer loop as ordinary Python, with a Lean proof of the rewrite.

The source is read symbolically, so spelling does not matter: temporaries,
while loops, offsets, comparison direction and the value returned on a miss are
all handled. Output needs neither this package nor Lean. Nothing is imported.
"""
import ast
import copy
import difflib
from itertools import islice, product
from keyword import iskeyword
from math import prod
from pathlib import Path
import random
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import textwrap
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parent
STEPS = 5_000_000     # loop iterations spent testing one function
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
MIRROR = {ast.Lt: ast.Gt, ast.Gt: ast.Lt, ast.LtE: ast.GtE, ast.GtE: ast.LtE}
LEAN_OPS = {ast.Add: '+', ast.Sub: '-', ast.Mult: '*',
            ast.Lt: '<', ast.LtE: '≤', ast.Gt: '>', ast.GtE: '≥'}


class Decline(Exception):
    """Why a function was left alone, with the line responsible."""
    def __init__(self, why, node=None):
        super().__init__(why)
        self.line = getattr(node, 'lineno', None)


# Polynomials are {sorted tuple of names: nonzero coefficient}.
def add(p, q, k=1):
    r = dict(p)
    for m, c in q.items():
        r[m] = r.get(m, 0) + k*c
    return {m: c for m, c in r.items() if c}


def mul(p, q):
    r = {}
    for (m, a), (n, b) in product(p.items(), q.items()):
        t = tuple(sorted(m+n))
        r[t] = r.get(t, 0) + a*b
    if len(r) > 40:
        raise Decline('expression is too large')
    return {m: c for m, c in r.items() if c}


def const(p):
    """The integer value of a constant polynomial, else None."""
    return p.get((), 0) if set(p) <= {()} else None


def expr(text):
    return ast.parse(text, mode='eval').body


def text(p):
    """Polynomial as Python source, starting with a positive term if there is one."""
    out = ''
    for m, c in sorted(p.items(), key=lambda t: (t[1] < 0, not t[0])):
        body = '*'.join(([str(abs(c))] if abs(c) != 1 or not m else []) + list(m))
        out += (' - ' if c < 0 else ' + ') + body if out else ('-' if c < 0 else '') + body
    return out or '0'


def paren(s):
    return s if re.fullmatch(r'\w+', s) else f'({s})'


def linear(node, env):
    """Read an integer expression as a polynomial. Also return it with temporaries inlined."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return ({(): node.value} if node.value else {}), node
    if isinstance(node, ast.Name):
        if node.id not in env:
            raise Decline(f"'{node.id}' is not a parameter or a simple local", node)
        return env[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        p, t = linear(node.operand, env)
        return (mul({(): -1}, p), ast.UnaryOp(ast.USub(), t)) if isinstance(node.op, ast.USub) else (p, t)
    if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
        (p, a), (q, b) = linear(node.left, env), linear(node.right, env)
        r = mul(p, q) if isinstance(node.op, ast.Mult) else add(p, q, -1 if isinstance(node.op, ast.Sub) else 1)
        return r, ast.BinOp(a, node.op, b)
    raise Decline(f"'{ast.unparse(node)[:60]}' is outside +, - and * on integers", node)


def variable(name):
    return {(name,): 1}, ast.Name(name, ast.Load())


def comparison(node, env):
    """A polynomial that is >= 0 exactly when the comparison holds, and the inlined comparison."""
    if not isinstance(node, ast.Compare) or len(node.ops) != 1:
        raise Decline(f"condition '{ast.unparse(node)[:60]}' is not a single comparison", node)
    op = node.ops[0]
    if type(op) not in MIRROR:
        raise Decline(f"condition '{ast.unparse(node)[:60]}' must use <, <=, > or >=", node)
    (p, a), (q, b) = linear(node.left, env), linear(node.comparators[0], env)
    gap = add(p, q, -1) if isinstance(op, (ast.Gt, ast.GtE)) else add(q, p, -1)
    if isinstance(op, (ast.Gt, ast.Lt)):
        gap = add(gap, {(): 1}, -1)
    return gap, ast.Compare(a, [op], [b])


def slope(p, name, node):
    """Split p into a*name + b."""
    a, b = {}, {}
    for m, c in p.items():
        k = m.count(name)
        if k > 1:
            raise Decline(f"'{name}' appears with a power above one", node)
        rest = list(m)
        if k:
            rest.remove(name)
        (a if k else b)[tuple(rest)] = c
    return a, b


def substitute(node, name, value):
    class Sub(ast.NodeTransformer):
        def visit_Name(self, n):
            return copy.deepcopy(value) if n.id == name else n
    return Sub().visit(copy.deepcopy(node))


def target(node):
    if not isinstance(node, ast.Name):
        raise Decline('loop target is not a single name', node)
    return node.id


def span(node, env):
    """Bounds of range(...)."""
    if not (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
            and node.func.id == 'range' and not node.keywords and 1 <= len(node.args) <= 3):
        raise Decline(f"loops over '{ast.unparse(node)[:60]}' instead of range(...)", node)
    a = node.args
    if any(isinstance(x, ast.Starred) for x in a):
        raise Decline('starred range arguments', node)
    if len(a) == 3 and const(linear(a[2], env)[0]) != 1:
        raise Decline('range step is not 1', node)
    zero = ({}, ast.Constant(0))
    return (zero, linear(a[0], env)) if len(a) == 1 else (linear(a[0], env), linear(a[1], env))


def assignment(s, env):
    if isinstance(s, ast.AnnAssign) and s.value and isinstance(s.target, ast.Name) and s.simple:
        name, value = s.target.id, s.value
    elif isinstance(s, ast.Assign) and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name):
        name, value = s.targets[0].id, s.value
    else:
        raise Decline(f"unsupported statement '{ast.unparse(s).splitlines()[0][:60]}'", s)
    result = linear(value, env)
    # A short chain of t = t + t can double the expanded tree at every
    # assignment. Bound it before unparse, evaluation or Lean generation.
    if next(islice(ast.walk(result[1]), 1024, None), None) is not None:
        raise Decline('expanded temporary is too large', s)
    return name, result


def increment(s):
    """(name, added expression) for x += e, x = x + e or x = e + x."""
    if isinstance(s, ast.AugAssign) and isinstance(s.op, ast.Add) and isinstance(s.target, ast.Name):
        return s.target.id, s.value
    if (isinstance(s, ast.Assign) and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name)
            and isinstance(s.value, ast.BinOp) and isinstance(s.value.op, ast.Add)):
        name = s.targets[0].id
        for x, y in ((s.value.left, s.value.right), (s.value.right, s.value.left)):
            if isinstance(x, ast.Name) and x.id == name:
                return name, y
    return None


def stored(nodes):
    return {x.id for n in nodes for x in ast.walk(n)
            if isinstance(x, ast.Name) and isinstance(x.ctx, (ast.Store, ast.Del))}


def miss(rest, env, params):
    """The value after the loop, as source text."""
    if not rest:
        return 'None'
    if len(rest) != 1 or not isinstance(rest[0], ast.Return):
        raise Decline('something other than a return follows the loop', rest[0])
    v = rest[0].value
    if v is None or isinstance(v, ast.Constant):
        return ast.unparse(v) if v else 'None'
    if isinstance(v, ast.Name) and v.id in params and env.get(v.id, (None,))[0] == {(v.id,): 1}:
        return v.id
    return text(linear(v, env)[0])


def body_of(fn):
    b = fn.body
    doc = (b and isinstance(b[0], ast.Expr) and isinstance(b[0].value, ast.Constant)
           and type(b[0].value.value) is str)
    return b[1:] if doc else b, bool(doc)


def read(fn):
    """Recognize one loop. The result describes it independently of spelling."""
    a = fn.args
    params = [x.arg for x in a.posonlyargs+a.args+a.kwonlyargs]
    body, _ = body_of(fn)
    if stored(body) & set(params):
        raise Decline('a parameter is reassigned', fn)
    if any(isinstance(x, (ast.Global, ast.Nonlocal, ast.NamedExpr, ast.Yield, ast.YieldFrom))
           for x in ast.walk(fn)):
        raise Decline('uses global, nonlocal, := or yield', fn)
    env = {p: variable(p) for p in params}
    k = 0
    while k < len(body) and isinstance(body[k], (ast.Assign, ast.AnnAssign)):
        name, value = assignment(body[k], env)
        env[name] = value
        k += 1
    if k == len(body):
        raise Decline('no loop', fn)
    s, rest = body[k], body[k+1:]
    if isinstance(s, ast.Return) and isinstance(s.value, ast.Call):
        if rest:
            raise Decline('extra statements after reduction', rest[0])
        return reduction(s.value, env, params)
    if not isinstance(s, (ast.For, ast.While)):
        raise Decline(f"unsupported statement '{ast.unparse(s).splitlines()[0][:60]}'", s)
    if s.orelse:
        raise Decline('loop has an else clause', s)
    before, inside = dict(env), s.body
    for name in stored([s]):     # No value may carry over from an earlier iteration.
        env.pop(name, None)
    if isinstance(s, ast.For):
        i = target(s.target)
        if isinstance(s.iter, ast.Name) and s.iter.id in params:
            return nested(s, rest, before, params)
        lo, hi = span(s.iter, before)
    else:
        t = s.test
        if not (isinstance(t, ast.Compare) and len(t.ops) == 1):
            raise Decline('while condition is not a single comparison', s)
        left, op, right = t.left, type(t.ops[0]), t.comparators[0]
        last = increment(s.body[-1])
        if not last or not isinstance(last[1], ast.Constant) or type(last[1].value) is not int or last[1].value != 1:
            raise Decline('while loop does not end by adding 1 to its counter', s.body[-1])
        i = last[0]
        if isinstance(right, ast.Name) and right.id == i:
            left, right, op = right, left, MIRROR.get(op)
        if not (isinstance(left, ast.Name) and left.id == i and op in (ast.Lt, ast.LtE)):
            raise Decline(f"while condition is not '{i} < stop'", s)
        if i not in before:
            raise Decline(f"'{i}' has no simple starting value", s)
        lo, hi = before[i], linear(right, env)
        if op is ast.LtE:
            hi = add(hi[0], {(): 1}), ast.BinOp(hi[1], ast.Add(), ast.Constant(1))
        inside = s.body[:-1]
        if i in stored(inside):
            raise Decline(f"'{i}' changes inside the loop", s)
    outside = dict(env)
    env[i] = variable(i)
    if not inside:
        raise Decline('empty loop', s)
    for t in inside[:-1]:
        name, value = assignment(t, env)
        if name == i:
            raise Decline(f"'{i}' changes inside the loop", t)
        env[name] = value
    end = inside[-1]
    if (isinstance(end, ast.If) and not end.orelse and len(end.body) == 1
            and isinstance(end.body[0], ast.Return)):
        v = end.body[0].value
        if not (isinstance(v, ast.Name) and v.id == i):
            raise Decline(f"returns something other than '{i}' on a hit", end)
        gap, cond = comparison(end.test, env)
        otherwise = miss(rest, outside, params)
        slope(gap, i, end)
        return SimpleNamespace(kind='crossing', i=i, lo=lo, hi=hi, gap=gap, cond=cond,
                               otherwise=otherwise, lists=())
    inc = increment(end)
    if inc:
        acc, value = inc
        if acc not in before or acc == i:
            raise Decline(f"'{acc}' has no simple starting value", end)
        if acc in stored(inside[:-1]):
            raise Decline(f"'{acc}' is overwritten inside the loop", end)
        finish(rest, acc)
        term = linear(value, env)
        slope(term[0], i, end)
        return SimpleNamespace(kind='sum', i=i, lo=lo, hi=hi, term=term, start=before[acc], lists=())
    raise Decline("loop body is not 'if ...: return i' or 'total += ...'", end)


def finish(rest, acc):
    if not (len(rest) == 1 and isinstance(rest[0], ast.Return)
            and isinstance(rest[0].value, ast.Name) and rest[0].value.id == acc):
        raise Decline(f"does not simply return '{acc}' after the loop", rest[0] if rest else None)


def reduction(call, env, params):
    if not (isinstance(call.func, ast.Name) and call.func.id == 'sum' and not call.keywords
            and len(call.args) == 1 and isinstance(call.args[0], (ast.GeneratorExp, ast.ListComp))):
        raise Decline('no loop', call)
    c = call.args[0]
    if any(g.is_async for g in c.generators):
        raise Decline('async generator', call)
    gens = c.generators
    if len(gens) == 2:
        tests = [t for g in gens for t in g.ifs]
        if isinstance(c.elt, ast.Compare) and not tests:
            test = c.elt
        elif len(gens[1].ifs) == 1 == len(tests) and isinstance(c.elt, ast.Constant) and c.elt.value == 1 and type(c.elt.value) is int:
            test = tests[0]
        else:
            raise Decline('expected 1 for each pair meeting one condition', call)
        return pairs([(target(g.target), g.iter) for g in gens], test, env, params)
    if len(gens) != 1:
        raise Decline('more than two nested generators', call)
    g = gens[0]
    if g.ifs:
        raise Decline('filtered sum over a single range', call)
    i = target(g.target)
    lo, hi = span(g.iter, env)
    term = linear(c.elt, {**env, i: variable(i)})
    slope(term[0], i, call)
    return SimpleNamespace(kind='sum', i=i, lo=lo, hi=hi, term=term, start=({}, ast.Constant(0)), lists=())


def nested(s, rest, env, params):
    if len(s.body) != 1 or not isinstance(s.body[0], ast.For) or s.body[0].orelse:
        raise Decline('loop over a list is not a plain pair of nested loops', s)
    t = s.body[0]
    if len(t.body) != 1 or not isinstance(t.body[0], ast.If) or t.body[0].orelse or len(t.body[0].body) != 1:
        raise Decline("inner loop is not 'if ...: total += 1'", t)
    inc = increment(t.body[0].body[0])
    if not inc or not isinstance(inc[1], ast.Constant) or type(inc[1].value) is not int or inc[1].value != 1:
        raise Decline("inner loop is not 'if ...: total += 1'", t)
    if inc[0] not in env or env[inc[0]][0] != {}:
        raise Decline(f"'{inc[0]}' does not start at 0", s)
    if inc[0] in (target(s.target), target(t.target)):
        raise Decline(f"'{inc[0]}' is also a loop variable", s)
    finish(rest, inc[0])
    env = {k: v for k, v in env.items() if k not in stored([s])}
    return pairs([(target(s.target), s.iter), (target(t.target), t.iter)], t.body[0].test, env, params)


def pairs(loops, test, env, params):
    (x, xs), (y, ys) = loops
    for v in (xs, ys):
        if not (isinstance(v, ast.Name) and v.id in params):
            raise Decline(f"loops over '{ast.unparse(v)[:60]}' instead of a list parameter", v)
    if x == y or {x, y} & set(params):
        raise Decline('loop names are reused', test)
    gap, cond = comparison(test, {**env, x: variable(x), y: variable(y)})
    a, b = slope(gap, y, test)
    if const(a) not in (1, -1):
        raise Decline(f"'{y}' must appear with coefficient 1 or -1", test)
    names = {n for m in gap for n in m}
    if names & {xs.id, ys.id}:
        raise Decline('a list is used as a number', test)
    return SimpleNamespace(kind='pairs', x=x, y=y, xs=xs.id, ys=ys.id, side=const(a), rest=b, cond=cond,
                           lists=(xs.id, ys.id))


def fresh(name, used):
    while name in used:
        name += '_'
    used.add(name)
    return name


def plan(fn, loop):
    """Fast path as (assignment lines, returned expression). Lean reads the same expressions."""
    used = {x.id for x in ast.walk(fn) if isinstance(x, ast.Name)} | {x.arg for x in ast.walk(fn) if isinstance(x, ast.arg)}
    used |= {'type', 'int', 'list', 'tuple', 'all', 'max', 'sum', 'len', 'sorted', 'bisect_left', 'bisect_right'}
    if loop.kind == 'crossing':
        first = fresh('first', used)
        a, b = slope(loop.gap, loop.i, fn)
        k, lo = const(a), text(loop.lo[0])
        root = (f'-{paren(text(b))}' if const(b) is None else text(mul({(): -1}, b))) if k == 1 else (
            f'-({paren(text(b))} // {paren(text(a))})')
        value = lo if k is not None and k <= 0 else f'max({lo}, {root})'
        if k is None:
            value += f' if {text(a)} > 0 else {lo}'
        hit = ast.unparse(substitute(loop.cond, loop.i, ast.Name(first, ast.Load())))
        loop.first, loop.value = first, value
        loop.test = f'{first} < {text(loop.hi[0])} and {hit}'
    elif loop.kind == 'sum':
        n = fresh('n', used)
        a, b = slope(loop.term[0], loop.i, fn)
        c = add(b, mul(a, loop.lo[0]))
        width = f'max(0, {text(add(loop.hi[0], loop.lo[0], -1))})'
        terms = [text(loop.start[0])] if loop.start[0] else []
        if a:
            tri = f'({n} * ({n} - 1) // 2)'
            terms.append(tri if const(a) == 1 else f'{paren(text(a))} * {tri}')
        if c:
            terms.append(n if const(c) == 1 else f'{paren(text(c))} * {n}')
        loop.n, loop.width, loop.result, loop.a, loop.c = n, width, ' + '.join(terms) or '0', a, c
    else:
        loop.order = fresh('ordered', used)
        # side*y + rest >= 0
        loop.bound = text(loop.rest if loop.side == -1 else mul({(): -1}, loop.rest))
    return fast_path(loop)


def fast_path(loop):
    """Render the exact expressions that the proof reads."""
    if loop.kind == 'crossing':
        return [f'{loop.first} = {loop.value}'], f'{loop.first} if {loop.test} else {loop.otherwise}', None
    if loop.kind == 'sum':
        setup = [f'{loop.n} = {loop.width}'] if loop.a or loop.c else []
        return setup, loop.result, None
    order, bound = loop.order, loop.bound
    if loop.side == -1:
        value, helper = f'sum(bisect_right({order}, {bound}) for {loop.x} in {loop.xs})', 'bisect_right'
    else:
        value, helper = f'sum(len({order}) - bisect_left({order}, {bound}) for {loop.x} in {loop.xs})', 'bisect_left'
    return [f'{order} = sorted({loop.ys})'], value, helper


def scopes(tree):
    """Yield (qualified name, function, names bound in enclosing scopes)."""
    def bound(node):
        names, stack = set(), list(ast.iter_child_nodes(node))
        while stack:
            x = stack.pop()
            if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                names.add(x.name)
                continue
            if isinstance(x, ast.Lambda):
                continue
            if isinstance(x, ast.alias):
                names.add((x.asname or x.name).split('.')[0])
            elif isinstance(x, ast.arg):
                names.add(x.arg)
            elif isinstance(x, ast.Name) and isinstance(x.ctx, (ast.Store, ast.Del)):
                names.add(x.id)
            elif isinstance(x, ast.ExceptHandler) and x.name:
                names.add(x.name)
            elif isinstance(x, (ast.MatchAs, ast.MatchStar)) and x.name:
                names.add(x.name)
            elif isinstance(x, ast.MatchMapping) and x.rest:
                names.add(x.rest)
            stack.extend(ast.iter_child_nodes(x))
        return names

    # A walrus in a decorator, default or base can bind a name outside its
    # definition. Conservatively include such targets as for global statements.
    top = bound(tree)
    for x in ast.walk(tree):
        if isinstance(x, ast.Global):
            top.update(x.names)
        elif isinstance(x, ast.NamedExpr):
            top.add(x.target.id)

    def visit(node, prefix, outer):
        # PEP 695 type parameters are in scope in nested functions and methods.
        if getattr(node, 'type_params', ()):
            outer = outer | {a.name for a in node.type_params}
        for x in ast.iter_child_nodes(node):
            if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if isinstance(x, ast.FunctionDef):
                    yield prefix+x.name, x, outer
                yield from visit(x, prefix+x.name+'.', outer | bound(x))
            elif isinstance(x, ast.ClassDef):
                yield from visit(x, prefix+x.name+'.', outer)
            else:
                yield from visit(x, prefix, outer)
    yield from visit(tree, '', top)


def interesting(fn):
    """Worth explaining: has a loop, or a sum over a generator, of its own."""
    stack = list(fn.body)
    while stack:
        x = stack.pop()
        if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)):
            continue
        if isinstance(x, (ast.For, ast.While)):
            return True
        if isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and x.func.id == 'sum':
            return True
        stack.extend(ast.iter_child_nodes(x))
    return False


def convert(fn, outer=frozenset(), *, int_only=False):
    """Return the recognized loop with the lines of its replacement attached, or raise Decline."""
    loop = read(fn)
    names = {a.arg for a in ast.walk(fn.args) if isinstance(a, ast.arg)} | stored(fn.body)
    for name in names:
        # A Unicode spelling can be legal in the source but become a keyword
        # when the guard uses the AST's normalized name.
        if iskeyword(name):
            raise Decline('identifier normalizes to a Python keyword', fn)
        # A method compiled in isolation can miss an alias with _Class__n.
        if (name.startswith('__') and not name.endswith('__') and
                any(k != name and k.startswith('_') and k.endswith(name) for k in names)):
            raise Decline('possible private name collision', fn)
    for a in ast.walk(fn.args):
        if isinstance(a, ast.arg) and isinstance(a.annotation, ast.Name) and a.annotation.id in ('float', 'complex', 'str'):
            raise Decline(f"'{a.arg}' is annotated {a.annotation.id}", a)
    setup, value, helper = plan(fn, loop)
    # Check every parameter the source reads, even where algebra cancelled it. A
    # parameter that is only handed back on a miss can have any type.
    body, _ = body_of(fn)
    seen = [x.id for t in body for x in ast.walk(t) if isinstance(x, ast.Name)]
    if loop.lists:
        # Only the two iterator positions may read these parameters. In
        # arithmetic, even cancelled terms can concatenate or repeat lists.
        for p in set(loop.lists):
            if seen.count(p) != loop.lists.count(p):
                raise Decline('list parameter used outside iteration', fn)
    order = [a.arg for a in fn.args.posonlyargs+fn.args.args+fn.args.kwonlyargs]
    end = body[-1]
    handed = end.value.id if isinstance(end, ast.Return) and isinstance(end.value, ast.Name) else None
    loop.ints = [p for p in order if p in seen and p not in loop.lists
                 and not (seen.count(p) == 1 and handed == p)]
    code = '\n'.join(setup+[value]) + (' type int list tuple all range' if not int_only else ' range')
    local = names | {a.name for a in getattr(fn, 'type_params', ())}
    clash = ({'type', 'int', 'list', 'tuple', 'all', 'max', 'sum', 'len', 'sorted', 'range'} & (outer | local) |
             {'bisect_left', 'bisect_right'} & local) & set(re.findall(r'\w+', code))
    # A reduction can remove the source call entirely. Its binding still
    # matters, since the isolated comparison uses the real built-in.
    if isinstance(end, ast.Return) and isinstance(end.value, ast.Call):
        clash |= {'sum'} & (local | outer)
    if clash or '*' in outer:
        raise Decline(f"rebinds {', '.join(sorted(clash)) or 'names through import *'}", fn)
    loop.setup, loop.answer, loop.int_only = setup, value, int_only
    loop.lines = render(loop, setup, value, helper)
    return loop


def render(loop, setup, value, helper):
    lines = ([f'from bisect import {helper}'] if helper else []) + setup + [f'return {value}']
    if loop.int_only:
        return lines
    tests = []
    if loop.ints:
        tests.append(' is '.join(f'type({p})' for p in loop.ints) + ' is int')
    for v in dict.fromkeys(loop.lists):
        tests.append(f'(type({v}) is list or type({v}) is tuple) and all(type(v) is int for v in {v})')
    guard = ([f'if ({tests[0]}' if len(tests) > 1 else f'if {tests[0]}:'] +
             [f'        and {t}' for t in tests[1:]] if tests else [])
    if len(tests) > 1:
        guard[-1] += '):'
    return (['# Same result as the loop below for plain integers.'] + guard +
            [('    ' if tests else '')+x for x in lines])


def split(source):
    """Lines as Python counts them. str.splitlines also breaks at form feeds and U+2028."""
    return re.findall(r'[^\n]*\n|[^\n]+', source)


def splice(source, fn, loop, int_only):
    """Edit only the lines of this function. Comments elsewhere and formatting survive."""
    rows = split(source)
    body, _ = body_of(fn)
    if body[0].lineno == fn.lineno or (body is not fn.body and fn.body[0].end_lineno == body[0].lineno):
        raise Decline('function body shares a line with its header', fn)
    pad = rows[body[0].lineno-1][:body[0].col_offset]
    if pad.strip():
        raise Decline('several statements share a line', body[0])
    new = [pad+x+'\n' for x in loop.lines]
    stop = body[-1].end_lineno if int_only else body[0].lineno-1
    if int_only and rows[stop-1].encode()[body[-1].end_col_offset:].strip()[:1] == b';':
        raise Decline('several statements share a line', body[-1])
    return ''.join(rows[:body[0].lineno-1]+new+rows[stop:])


def isolated(fn, body):
    f = copy.deepcopy(fn)
    f.decorator_list, f.returns, f.body = [], None, body
    if hasattr(f, 'type_params'):
        f.type_params = []
    f.args.defaults, f.args.kw_defaults = [], [None]*len(f.args.kwonlyargs)
    for a in ast.walk(f.args):
        if isinstance(a, ast.arg):
            a.annotation = None
    space = {}
    exec(compile(ast.fix_missing_locations(ast.Module([f], [])), '<isc emit>', 'exec', dont_inherit=True), space)
    return space[fn.name]


def callables(fn, loop):
    """The original and the bare fast path, without decorators, defaults or annotations."""
    head = [f'from bisect import {h}' for h in ('bisect_left', 'bisect_right') if h in loop.answer]
    fast = ast.parse('\n'.join(['def f():']+['    '+x for x in head+loop.setup+['return '+loop.answer]])).body[0].body
    return isolated(fn, copy.deepcopy(fn.body)), isolated(fn, fast)


def range_probe(fn, loop):
    """Extract the original bounds, initial value or miss, and one iteration.

    Only called after structural recognition. Use source statements directly,
    independently of polynomial simplification or the generated root formula.
    """
    body = copy.deepcopy(body_of(fn)[0])
    k = next(i for i, s in enumerate(body) if not isinstance(s, (ast.Assign, ast.AnnAssign)))
    stmt = body[k]
    name = fresh('_term', {n.id for n in ast.walk(fn) if isinstance(n, ast.Name)}
                 | {n.arg for n in ast.walk(fn) if isinstance(n, ast.arg)})
    term = ast.parse('def f(i): pass').body[0]
    term.name, term.args.args[0].arg = name, loop.i
    if isinstance(stmt, ast.Return):
        gen = stmt.value.args[0]
        bounds, default = gen.generators[0].iter, ast.Constant(0)
        term.body = [ast.Return(gen.elt)]
    else:
        steps = stmt.body
        if isinstance(stmt, ast.For):
            bounds = stmt.iter
        else:
            steps = steps[:-1]  # final counter increment
            t = stmt.test
            stop = t.comparators[0] if isinstance(t.left, ast.Name) and t.left.id == loop.i else t.left
            if isinstance(t.ops[0], (ast.LtE, ast.GtE)):
                stop = ast.BinOp(stop, ast.Add(), ast.Constant(1))
            bounds = ast.Call(ast.Name('range', ast.Load()), [ast.Name(loop.i, ast.Load()), stop], [])
        if loop.kind == 'sum':
            acc, value = increment(steps[-1])
            default = ast.Name(acc, ast.Load())
        else:
            value = steps[-1].test
            default = (body[k+1].value if k+1 < len(body) else None) or ast.Constant(None)
        term.body = steps[:-1] + [ast.Return(value)]
    triple = ast.Tuple([bounds, default, ast.Name(name, ast.Load())], ast.Load())
    return isolated(fn, body[:k]+[term, ast.Return(triple)])


def probe_answer(kind, bounds, default, term):
    """Endpoint pairing for affine sums, binary search for an affine predicate."""
    lo, hi = bounds.start, bounds.stop
    if bounds.step != 1:
        raise Decline('unexpected range step in source probe')
    if lo >= hi:
        return default
    if kind == 'sum':
        return default + (hi-lo)*(term(lo)+term(hi-1))//2
    if term(lo):
        return lo
    if not term(hi-1):
        return default
    # False at the first and true at the last implies a rising predicate.
    if (hi-lo).bit_length() > 512:
        raise Decline('range exceeds binary search probe budget')
    hi -= 1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if term(mid):
            hi = mid
        else:
            lo = mid
    return hi


def evaluate(p, values):
    return sum(c*prod(values[n] for n in m) for m, c in p.items())


def compare(fn, loop, trials=400, seed=0, *, proof_pending=False):
    """Run both versions on small inputs. Only the recognized arithmetic is executed.

    Over-budget trials are skipped unless a Lean proof is required before
    output. In that case, compare against an independent source probe.
    """
    slow, fast = callables(fn, loop)
    probe = None
    loop.probed = 0
    rng = random.Random(seed)
    a = fn.args
    budget, skipped, ran = STEPS, 0, 0
    if not loop.ints and not loop.lists:
        trials = 1
    for t in range(trials):
        size = 2 + t % 12
        value = lambda p: ([rng.randint(-size, size) for _ in range(rng.randrange(7))] if p in loop.lists
                           else rng.randint(-size, size) if p in loop.ints else object())
        args = [value(p.arg) for p in a.posonlyargs+a.args]
        kw = {p.arg: value(p.arg) for p in a.kwonlyargs}
        reference = slow
        if loop.kind != 'pairs':
            named = {**dict(zip([p.arg for p in a.posonlyargs+a.args], args)), **kw}
            size = max(0, evaluate(loop.hi[0], named) - evaluate(loop.lo[0], named))
            if size > budget:
                if not proof_pending:
                    skipped += 1
                    continue
                if probe is None:
                    probe = range_probe(fn, loop)
                reference = probe
                loop.probed += 1
            else:
                budget -= size
                ran += size > 0
        x = reference(*args, **kw)
        if reference is probe:
            x = probe_answer(loop.kind, *x)
        y = fast(*args, **kw)
        if type(x) is not type(y) or x != y:
            raise AssertionError(f'{fn.name}{tuple(args)} returned {x!r} but the rewrite returned {y!r}')
    if skipped and ran < 5:
        raise Decline('loop is too long to test, even on small inputs', fn)
    return trials-skipped


def lean(node, names, positive=None):
    """Translate the supported AST exactly. positive names a guarded divisor by AST dump."""
    if isinstance(node, str):
        node = expr(node)
    go = lambda n: lean(n, names, positive)
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return f'({node.value} : Int)'
    if isinstance(node, ast.Name) and node.id in names:
        return names[node.id]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f'(- {go(node.operand)})'
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.FloorDiv):
        # Int.fdiv is total. Python division requires a nonzero denominator.
        d = node.right
        literal = isinstance(d, ast.Constant) and type(d.value) is int and d.value > 0
        if not literal and ast.dump(d) != positive:
            raise RuntimeError('unguarded divisor in emitted Python')
        return f'(Int.fdiv {go(node.left)} {go(node.right)})'
    if isinstance(node, ast.BinOp) and type(node.op) in LEAN_OPS:
        return f'({go(node.left)} {LEAN_OPS[type(node.op)]} {go(node.right)})'
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and type(node.ops[0]) in MIRROR:
        return f'({go(node.left)} {LEAN_OPS[type(node.ops[0])]} {go(node.comparators[0])})'
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        return '(' + ' ∧ '.join(map(go, node.values)) + ')'
    if isinstance(node, ast.IfExp):
        t = node.test
        if (isinstance(t, ast.Compare) and len(t.ops) == 1 and isinstance(t.ops[0], ast.Gt)
                and isinstance(t.comparators[0], ast.Constant) and t.comparators[0].value == 0):
            return f'(if {go(t)} then {lean(node.body, names, ast.dump(t.left))} else {go(node.orelse)})'
    if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == 'max'
            and len(node.args) == 2 and not node.keywords):
        return f'(max {go(node.args[0])} {go(node.args[1])})'
    raise RuntimeError(f'unsupported proof expression: {ast.dump(node)[:120]}')


def theorem(loop, tag):
    """The loop as written, the emitted expression, and a proof that they agree."""
    setup, answer, helper = fast_path(loop)
    if (loop.setup, loop.answer, loop.lines) != (setup, answer, render(loop, setup, answer, helper)):
        raise RuntimeError('tested or emitted Python differs from the proof model')
    names = {p: f'p{k}' for k, p in enumerate(loop.ints)}
    sig = f"({' '.join(names.values())} : Int)" if names else ''
    use = ' '.join(names.values())
    L = lambda n, /, **more: lean(n, {**names, **more})
    if loop.kind == 'crossing':
        a, b = slope(loop.gap, loop.i, None)
        lo, hi = L(loop.lo[1]), L(loop.hi[1])
        hit = f'(fun i : Int => decide {L(loop.cond, **{loop.i: "i"})})'
        a, b = L(text(a)), L(text(b))
        return f'''
def source{tag} {sig} : Option Int := Emit.search {hit} {lo} ({hi} - {lo}).toNat

def emitted{tag} {sig} : Option Int :=
  let first := {L(loop.value)}
  if {L(loop.test, **{loop.first: "first"})} then some first else none

theorem agrees{tag} {sig} : source{tag} {use} = emitted{tag} {use} := by
  have h := Emit.crossing_at {hit} {a} {b} {lo} {hi} {L(loop.value)} {L(text(loop.hi[0]))}
    (by intro i; rw [decide_eq_true_eq]; constructor <;> intro q <;> grind)
    (by first | rfl | grind | (simp <;> grind)) (by first | rfl | grind)
  simp only [decide_eq_true_eq] at h
  exact h
'''
    if loop.kind == 'sum':
        lo, hi = L(loop.lo[1]), L(loop.hi[1])
        f = f'(fun i : Int => {L(loop.term[1], **{loop.i: "i"})})'
        a, c = L(text(loop.a)), L(text(loop.c))
        return f'''
def source{tag} {sig} : Int := Emit.total {f} {lo} ({hi} - {lo}).toNat {L(loop.start[1])}

def emitted{tag} {sig} : Int :=
  let n := {L(loop.width)}
  {L(loop.result, **{loop.n: "n"})}

theorem agrees{tag} {sig} : source{tag} {use} = emitted{tag} {use} := by
  refine (Emit.series {f} {a} {c} {lo} {hi} {L(loop.start[1])} {L(loop.width)}
    (by intro k; grind) (by first | rfl | (congr 1; grind))).trans ?_
  unfold emitted{tag}
  try dsimp only
  all_goals generalize {L(loop.width)} = n
  all_goals generalize Int.fdiv (n * (n - 1)) 2 = t
  all_goals grind
'''
    lists = {v: f'l{k}' for k, v in enumerate(dict.fromkeys(loop.lists))}
    sig += f" ({' '.join(lists.values())} : List Int)"
    use += ' ' + ' '.join(lists.values())
    hit = f'(fun x y : Int => decide {L(loop.cond, **{loop.x: "x", loop.y: "y"})})'
    v = f'(fun x : Int => {L(loop.bound, **{loop.x: "x"})})'
    xs, ys = lists[loop.xs], lists[loop.ys]
    value, rule = ((f'Emit.bisectRight (Emit.sorted {ys}) ({v} x)', 'pairs_right') if loop.side == -1 else
                   (f'((Emit.sorted {ys}).length : Int) - Emit.bisectLeft (Emit.sorted {ys}) ({v} x)', 'pairs_left'))
    return f'''
def source{tag} {sig} : Int := Emit.pairs {hit} {xs} {ys}

def emitted{tag} {sig} : Int := ({xs}.map fun x => {value}).sum

theorem agrees{tag} {sig} : source{tag} {use} = emitted{tag} {use} :=
  Emit.{rule} {hit} {v} {xs} {ys}
    (by intro x y; rw [decide_eq_true_eq]; constructor <;> intro q <;> grind)
'''


def certificate(loops):
    """One standalone Lean file for any number of rewrites."""
    parts = [(ROOT/'Emit.lean').read_text(encoding='utf-8'), 'set_option linter.unusedVariables false']
    for k, loop in enumerate(loops):
        parts += [theorem(loop, k), f'#print axioms agrees{k}\n']
    return '\n'.join(parts)


def prove(loops, executable='lean', timeout=300):
    """Raise unless Lean accepts every rewrite using only the standard axioms."""
    exe = shutil.which(str(executable))
    if not exe:
        raise FileNotFoundError('Lean missing')
    with TemporaryDirectory() as d:
        path = Path(d)/'Rewrite.lean'
        path.write_text(certificate(loops), encoding='utf-8')
        p = subprocess.run([exe, '-DwarningAsError=true', str(path)], capture_output=True,
                           text=True, encoding='utf-8', timeout=timeout)
    log = p.stdout+p.stderr
    if p.returncode:
        log = re.sub(r"(?m)^'agrees\d+' .*\n?", '', log)
        raise RuntimeError('Lean rejected the rewrite\n'+log[:3000])
    for k in range(len(loops)):
        found = re.findall(rf"^'agrees{k}' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M)
        if len(found) != 1 or (found[0] and not set(re.split(r',\s*', found[0])) <= AXIOMS):
            raise RuntimeError(f'missing or unapproved axioms: {found}')
    return len(loops)


def files(paths):
    for p in map(Path, paths):
        yield from sorted(p.rglob('*.py')) if p.is_dir() else [p]


def rewrite(source, *, function=None, int_only=False, verify=False):
    """Return rewritten Python. Large-range probes require a successful Lean proof."""
    result = _prepare(source, function=function, int_only=int_only, proof_pending=verify)
    if verify and result[1]:
        prove([g.loop for g in result[1]])
    return result


def _prepare(source, *, function, int_only, proof_pending):
    """Return (new source, accepted rows, declined rows). Never executes the module."""
    tree = ast.parse(source)
    good, bad, edits = [], [], []
    for index, (name, fn, outer) in enumerate(scopes(tree)):
        if function is not None and name != function and fn.name != function:
            continue
        try:
            loop = convert(fn, outer, int_only=int_only)
            splice(source, fn, loop, int_only)
            compare(fn, loop, proof_pending=proof_pending)
        except (SyntaxError, ValueError, RecursionError, OverflowError) as why:
            bad.append(dict(function=name, line=fn.lineno, reason=f'unsupported expression: {why}'))
            continue
        except AssertionError as why:     # one bad reading must not end a scan
            bad.append(dict(function=name, line=fn.lineno, reason=f'failed its own test, please report: {why}'))
            continue
        except Decline as why:
            if function is not None or interesting(fn):
                bad.append(dict(function=name, line=why.line or fn.lineno, reason=str(why)))
            continue
        good.append(SimpleNamespace(function=name, index=index, line=fn.lineno, loop=loop))
        edits.append((fn, loop))
    for fn, loop in sorted(edits, key=lambda e: -e[0].lineno):
        source = splice(source, fn, loop, int_only)
    ast.parse(source)
    return source, good, bad


def diff(old, new, path):
    name = Path(path).as_posix().lstrip('/')
    return ''.join(x if x.endswith('\n') else x+'\n\\ No newline at end of file\n' for x in difflib.unified_diff(
        split(old), split(new), 'a/'+name, 'b/'+name))


def functions(source, good):
    """Just the rewritten functions, for reading or pasting."""
    tree = ast.parse(source)
    found = [fn for _, fn, _ in scopes(tree)]     # by position, since names can repeat
    rows = source.split('\n')
    out = []
    for g in good:
        fn = found[g.index]
        start = min([fn.lineno]+[d.lineno for d in fn.decorator_list])
        out.append(textwrap.dedent('\n'.join(rows[start-1:fn.end_lineno])))
    return '\n\n\n'.join(out)
