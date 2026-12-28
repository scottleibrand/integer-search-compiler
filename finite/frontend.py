"""Extract small additive terms and constraints from trusted, pure Python."""
import ast
import builtins
import copy
from dataclasses import dataclass
from inspect import getsource, getclosurevars, signature
from itertools import product
from math import prod, isqrt
from operator import index
from textwrap import dedent

from views import Factored, Program, prime


class BudgetError(ValueError):
    """A conservative plan would exceed the requested cell budget."""


@dataclass(frozen=True)
class Factor:
    axes: tuple
    values: tuple
    representation: str = 'integer'


@dataclass(frozen=True)
class Limit:
    terms: tuple
    cap: int


def evaluate(node, env):
    return eval(compile(ast.fix_missing_locations(ast.Expression(node)), '<finite>', 'eval'), env)


def uses(node, name):
    return any(isinstance(n, ast.Name) and n.id == name for n in ast.walk(node))


def body(fn):
    tree = ast.parse(dedent(getsource(fn)))
    if len(tree.body) != 1 or not isinstance(tree.body[0], ast.FunctionDef):
        raise ValueError('supply a named Python function with available source')
    func = tree.body[0]
    items = func.body[1:] if ast.get_docstring(func) is not None else func.body
    if len(items) != 1 or not isinstance(items[0], ast.Return) or len(signature(fn).parameters) != 1:
        raise ValueError('expected a single argument and one return expression')
    if len(func.args.args) != 1 or func.decorator_list:
        raise ValueError('expected an undecorated function with a positional argument')
    expr = items[0].value
    if expr is None or any(isinstance(n, (ast.Lambda, ast.NamedExpr, ast.Yield)) for n in ast.walk(expr)):
        raise ValueError('unsupported expression')
    return expr, func.args.args[0].arg, {**vars(builtins), **fn.__globals__, **getclosurevars(fn).nonlocals}


def bind(target, item, env, arg):
    if isinstance(target, ast.Name) and target.id != arg:
        env[target.id] = item
    elif isinstance(target, (ast.Tuple, ast.List)):
        for t, v in zip(target.elts, item, strict=True):
            bind(t, v, env, arg)
    else:
        raise ValueError('generator target must not rebind the assignment')


def expand(expr, env, arg, name, budget):
    """Unroll sums/all over fixed iterables. Every index must be static."""
    if not isinstance(expr, ast.Call) or len(expr.args) != 1:
        return None
    fn = expr.func
    if isinstance(fn, ast.Name) and env.get(fn.id) is getattr(builtins, name):
        if expr.keywords:
            return None
    elif (isinstance(fn, ast.Attribute) and fn.attr == name and
          isinstance(fn.value, ast.Name) and
          getattr(env.get(fn.value.id), '__name__', None) == 'numpy'):
        if name == 'sum':
            if (len(expr.keywords) != 1 or expr.keywords[0].arg != 'dtype' or
                    not isinstance(expr.keywords[0].value, ast.Name) or
                    env.get(expr.keywords[0].value.id) is not object):
                raise ValueError('use np.sum([...], dtype=object) for exact arithmetic')
        elif expr.keywords:
            raise ValueError('unsupported numpy reduction arguments')
        if isinstance(expr.args[0], ast.GeneratorExp):
            raise ValueError('NumPy reductions require a list')
    else:
        return None
    it = expr.args[0]
    if isinstance(it, (ast.List, ast.Tuple)):
        return ((n, env) for n in it.elts)
    if not isinstance(it, (ast.GeneratorExp, ast.ListComp)):
        return None

    def loop(k, scope):
        if k == len(it.generators):
            yield it.elt, scope
            return
        g = it.generators[k]
        if g.is_async or uses(g.iter, arg) or any(uses(test, arg) for test in g.ifs):
            raise ValueError('generator domains and filters must be independent of the assignment')
        for val in evaluate(g.iter, scope):
            budget[0] -= 1
            if budget[0] < 0:
                raise BudgetError('generator expansion limit')
            local = scope.copy()
            bind(g.target, val, local, arg)
            if all(evaluate(test, local) for test in g.ifs):
                yield from loop(k+1, local)
    return loop(0, env)


def power(q):
    # A small prime-power divisor can use a capped exponent instead of its residue.
    if not 2 <= q <= 10**7:
        return None
    p = next((i for i in range(2, isqrt(q)+1) if q % i == 0), q)
    k = 0
    while q % p == 0:
        q //= p
        k += 1
    return (p, k) if q == 1 and prime(p) else None


def projection(expr, arg, axes):
    """Recognize polynomial residues or divisibility by a prime power."""
    if not 1 <= len(axes) <= 2:
        return
    mod = expr
    test = None
    if (isinstance(expr, ast.Compare) and len(expr.ops) == 1 and
            isinstance(expr.ops[0], (ast.Eq, ast.NotEq)) and
            isinstance(expr.comparators[0], ast.Constant) and expr.comparators[0].value == 0):
        mod, test = expr.left, isinstance(expr.ops[0], ast.Eq)
    if not (isinstance(mod, ast.BinOp) and isinstance(mod.op, ast.Mod)
            and isinstance(mod.right, ast.Constant) and type(mod.right.value) is int
            and mod.right.value > 0):
        return
    q = mod.right.value
    if any(isinstance(n, (ast.Name, ast.Call)) and
           (not isinstance(n, ast.Name) or n.id != arg) for n in ast.walk(mod.left)):
        return
    class Rename(ast.NodeTransformer):
        def visit_Subscript(self, n):
            if isinstance(n.value, ast.Name) and n.value.id == arg:
                return ast.Name('xy'[axes.index(n.slice.value)], ast.Load())
            raise ValueError('unsupported lookup')
    try:
        text = ast.unparse(Rename().visit(copy.deepcopy(mod.left)))
        pk = power(q) if test is not None else None
        if pk and not any(isinstance(n, (ast.Add, ast.Sub, ast.FloorDiv, ast.Mod)) for n in ast.walk(mod.left)):
            p, k = pk
            program = Program([('vp', text, p, k)])
            return 'capped exponent', lambda xs: (program(*xs)[0] == k) == test
        program = Program([('mod', text, q)])
        if test is None:
            return 'residue', lambda xs: program(*xs)[0]
        return 'residue', lambda xs: (program(*xs)[0] == 0) == test
    except ValueError:
        return None


class Extract:
    def __init__(self, domains, budget, score_table=None):
        self.score_table = score_table
        self.keys = []
        self.domains = domains
        self.left = budget
        self.unroll = [budget]

    def factor(self, expr, env, arg, predicate=False):
        found = set()
        size = len(self.domains)

        class Reads(ast.NodeTransformer):
            def visit_Name(self, n):
                if n.id == arg:
                    raise ValueError('use individual assignment coordinates')
                return n

            def visit_Subscript(self, n):
                if isinstance(n.value, ast.Name) and n.value.id == arg:
                    if uses(n.slice, arg):
                        raise ValueError('assignment-dependent coordinate')
                    i = index(evaluate(n.slice, env))
                    if not -size <= i < size:
                        raise IndexError(i)
                    i %= size
                    found.add(i)
                    n.slice = ast.Constant(i)
                    return n
                return self.generic_visit(n)

        node = Reads().visit(copy.deepcopy(expr))
        axes = tuple(sorted(found))
        self.left -= prod(len(self.domains[i]) for i in axes)
        if self.left < 0:
            raise BudgetError('local tables exceed cell limit')
        if self.score_table is not None and not predicate:
            # Explicit dynamic scores keep the complete scope even when every
            # value happens to be equal in the first frame.
            if not (isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name)
                    and env.get(node.value.id) is self.score_table):
                raise ValueError('dynamic scores must all be direct reads from score_table')
            parts = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            for part in parts:
                if isinstance(part, (ast.Constant, ast.Name)):
                    continue
                if not (isinstance(part, ast.Subscript) and isinstance(part.value, ast.Name)
                        and part.value.id == arg and isinstance(part.slice, ast.Constant)):
                    raise ValueError('use fixed keys and individual assignment coordinates')
            fn = compile(ast.fix_missing_locations(ast.Expression(node.slice)), '<key>', 'eval')
            keys = tuple(eval(fn, env, {arg:dict(zip(axes,xs))})
                         for xs in product(*(self.domains[i] for i in axes)))
            self.keys.append(keys)
            return Factor(axes, tuple(map(index, map(self.score_table.__getitem__, keys))))
        projected = projection(node, arg, axes)
        if projected:
            rep, run = projected
        else:
            rep = 'integer'
            if any(isinstance(x, Factored) for i in axes for x in self.domains[i]):
                raise ValueError('factored values require a supported residue or divisibility test')
            if any(isinstance(n, (ast.ListComp, ast.GeneratorExp, ast.DictComp, ast.SetComp))
                   for n in ast.walk(node)):
                raise ValueError('nested reductions must be expanded first')
            fn = compile(ast.fix_missing_locations(ast.Expression(node)), '<factor>', 'eval')
            def run(xs):
                return eval(fn, env, {arg: dict(zip(axes, xs))})
        convert = (lambda v: int(bool(v))) if predicate else index
        values = tuple(convert(run(xs)) for xs in product(*(self.domains[i] for i in axes)))
        # Remove any axis with identical slices for *every* setting of the others.
        for i in reversed(axes):
            stride = prod(len(self.domains[j]) for j in axes if j > i)
            width = len(self.domains[i]) * stride
            if all(v == values[k//width*width + k%stride] for k,v in enumerate(values)):
                values = tuple(v for k,v in enumerate(values) if k%width < stride)
                axes = tuple(j for j in axes if j != i)
        return Factor(axes, values, rep)

    def terms(self, expr, arg, env):
        seq = expand(expr, env, arg, 'sum', self.unroll)
        if seq is not None:
            for item, local in seq:
                yield from self.terms(item, arg, local)
        elif isinstance(expr, ast.BinOp) and isinstance(expr.op, ast.Add):
            yield from self.terms(expr.left, arg, env)
            yield from self.terms(expr.right, arg, env)
        else:
            yield self.factor(expr, env, arg)

    def predicates(self, expr, arg, env):
        seq = expand(expr, env, arg, 'all', self.unroll)
        if seq is not None:
            for item, local in seq:
                yield from self.predicates(item, arg, local)
        elif isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
            for item in expr.values:
                yield from self.predicates(item, arg, env)
        elif (isinstance(expr, ast.Compare) and len(expr.ops) == 1 and
              isinstance(expr.ops[0], (ast.Lt, ast.LtE)) and not uses(expr.comparators[0], arg)
              and expand(expr.left,env,arg,'sum',self.unroll) is not None):
            cap = index(evaluate(expr.comparators[0], env)) - int(isinstance(expr.ops[0], ast.Lt))
            yield Limit(tuple(self.terms(expr.left, arg, env)), cap)
        else:
            yield self.factor(expr, env, arg, predicate=True)
