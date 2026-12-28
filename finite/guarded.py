"""Prototype for Boolean count queries with a fixed leading feature tuple."""
import ast
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from .cnf import count


def _expr(node, n):
    """Render only a total Boolean fragment over n ordinary bools."""
    match node:
        case ast.Constant(value=v) if type(v) is bool:
            return str(v).lower()
        case ast.Subscript(value=ast.Name(id='x'), slice=ast.Constant(value=i)) if (
            type(i) is int and 0 <= i < n
        ):
            return f'(xs[{i}]?.getD false)'
        case ast.BoolOp(op=op, values=vs):
            sep = ' && ' if isinstance(op, ast.And) else ' || '
            return '(' + sep.join(_expr(v, n) for v in vs) + ')'
        case ast.UnaryOp(op=ast.Not(), operand=v):
            return f'(!{_expr(v, n)})'
        case ast.IfExp(test=t, body=b, orelse=e):
            return f'(if {_expr(t,n)} then {_expr(b,n)} else {_expr(e,n)})'
    raise ValueError('unsupported source expression')


def _cnf(rows):
    def literal(v):
        return ('(!' if v < 0 else '(') + f'xs[{abs(v)-1}]?.getD false)'
    return ' && '.join('(' + (' || '.join(map(literal,c)) or 'false') + ')'
                       for c in rows) or 'true'


def prepare(source, n, prefix, clauses, *, lean='lean'):
    """source is the original Python expression in x, never a supplied proof."""
    if type(n) is not int or not 1 <= n <= 10 or type(prefix) is not tuple or (
        len(prefix) > n or any(type(x) is not bool for x in prefix)
    ):
        raise ValueError('expected 1..10 bits and a Boolean prefix')
    if type(source) is not str:
        raise ValueError('expected expression text')
    tree = ast.parse(source, mode='eval')
    spec = _expr(tree.body, n)
    code = compile(tree, '<predicate>', 'eval')
    guard = tuple((i if v else -i,) for i,v in enumerate(prefix, 1))
    rows = tuple(tuple(c) for c in clauses)
    result = count(n, guard + rows)  # validates every literal before rendering
    proof = Path(__file__).with_name('Cnf.lean').read_text() + f"""
open Configuration
set_option linter.unusedVariables false
def guardBits (xs : List Bool) : Bool := {_cnf(guard)}
def original (xs : List Bool) : Bool := {spec}
def proposed (xs : List Bool) : Bool := {_cnf(rows)}

theorem onDomain (xs : List Bool) (_h : guardBits xs = true) :
    original xs = proposed xs := by
  unfold guardBits at _h
  unfold original proposed
  grind

theorem dispatched (xs : List Bool) :
    (if guardBits xs then proposed xs else original xs) = original xs := by
  split
  · exact (onDomain xs ‹_›).symm
  · rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem answer : models {n} (fun xs => guardBits xs && original xs) = {result} := by
  refine Eq.trans (b := models {n} (fun xs => guardBits xs && proposed xs)) ?_ ?_
  · apply transfer
    intro xs
    cases h : guardBits xs
    · rfl
    · rw [onDomain xs h]
  · decide +kernel

#print axioms dispatched
#print axioms answer
"""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/'Check.lean'
        path.write_text(proof)
        p = subprocess.run([lean, '-j2', '-DwarningAsError=true', str(path)],
                           text=True, capture_output=True, timeout=30)
        if p.returncode or 'sorryAx' in p.stdout or "'answer'" not in p.stdout:
            raise ValueError('certificate rejected: ' + (p.stdout+p.stderr)[:900])

    def query(fixed):
        if type(fixed) is not tuple or len(fixed) > n:
            raise ValueError('expected a prefix tuple')
        # Check exact types before equality (1 == True, and user-defined __eq__).
        if all(type(v) is bool for v in fixed) and fixed == prefix:
            return result
        return sum(bool(eval(code, {'__builtins__': {}}, {'x': fixed + tail}))
                   for tail in product((False,True), repeat=n-len(fixed)))
    return query, proof
