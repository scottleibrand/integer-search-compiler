"""Lower a small integer pair-loop language and generate a proof for this site."""
import ast
from dataclasses import dataclass
import inspect
from pathlib import Path
import subprocess
import tempfile
import textwrap

from . import build, matcher


def _require(cond):
    if not cond:
        raise ValueError('unsupported pair source')


def _name(x):
    _require(isinstance(x, ast.Name))
    return x.id


def _int(x, n):
    return isinstance(x, ast.Constant) and type(x.value) is int and x.value == n


def _body(fn):
    body = fn.body
    if ast.get_docstring(fn) is not None:
        body = body[1:]
    if len(body) == 1:
        ret, = body
        _require(isinstance(ret, ast.Return) and isinstance(ret.value, ast.Call))
        call = ret.value
        _require(_name(call.func) == 'sum' and not call.keywords)
        gen, = call.args
        _require(isinstance(gen, ast.GeneratorExp))
        outer, inner = gen.generators
        _require(not outer.ifs and not outer.is_async and not inner.is_async)
        if inner.ifs:
            pred, = inner.ifs
            _require(_int(gen.elt, 1))
        else:
            pred = gen.elt
        reserved = ['sum']
    else:
        init, outer, ret = body
        _require(isinstance(init, ast.Assign) and _int(init.value, 0))
        target, = init.targets
        total = _name(target)
        _require(isinstance(ret, ast.Return) and _name(ret.value) == total)
        _require(isinstance(outer, ast.For) and not outer.orelse)
        inner, = outer.body
        _require(isinstance(inner, ast.For) and not inner.orelse)
        stmt, = inner.body
        if isinstance(stmt, ast.If):
            _require(not stmt.orelse)
            update, = stmt.body
            _require(isinstance(update, ast.AugAssign) and _int(update.value, 1))
            pred = stmt.test
        else:
            update = stmt
            _require(isinstance(update, ast.AugAssign))
            pred = update.value
        _require(_name(update.target) == total and isinstance(update.op, ast.Add))
        reserved = [total]
    args = [a.arg for a in fn.args.args]
    _require(len(args) == 3 and args[:2] == [_name(outer.iter), _name(inner.iter)])
    names = [_name(outer.target), _name(inner.target)]
    _require(len(set(args + names + reserved)) == 6)
    _require(isinstance(pred, ast.Compare))
    return names + [args[2]], pred


def _term(node, names):
    # Keep the expression tree for Lean. Separately infer its four coefficients.
    if isinstance(node, ast.Name):
        i = names.index(node.id)
        return '.'+'xyk'[i], tuple(int(i == j) for j in range(4))
    if isinstance(node, ast.Constant):
        _require(type(node.value) is int and node.value.bit_length() <= 256)
        return '(.lit %d)' % node.value, (0, 0, 0, node.value)
    _require(isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)))
    a, u = _term(node.left, names)
    b, v = _term(node.right, names)
    add = isinstance(node.op, ast.Add)
    return ('(.%s %s %s)' % ('add' if add else 'sub', a, b),
            tuple(x+y if add else x-y for x, y in zip(u, v)))


@dataclass(frozen=True)
class PairRule:
    left: str
    right: str
    strict: bool
    sx: int
    sy: int
    scale: int
    offset: int
    source_hash: str

    def normalize(self, xs, ys, k):
        return (xs if self.sx == 1 else tuple(-x for x in xs),
                ys if self.sy == 1 else tuple(-y for y in ys),
                self.scale*k+self.offset)


def lower(fn):
    """Return the emitted terms plus a live code/bindings guard, or decline."""
    try:
        src = textwrap.dedent(inspect.getsource(fn))
        node, = ast.parse(src).body
        shape = matcher.shape(node)
        _require(shape and sum(1 for _ in ast.walk(node)) <= 128)
        names, pred = _body(node)
        op, = pred.ops
        rhs, = pred.comparators
        lhs = pred.left
        _require(isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)))
        if isinstance(op, (ast.Gt, ast.GtE)):
            lhs, rhs = rhs, lhs
        strict = isinstance(op, (ast.Lt, ast.Gt))
        left, a = _term(lhs, names)
        right, b = _term(rhs, names)
        sx, sy, slope, constant = (x-y for x,y in zip(a,b))
        _require(abs(sx) == abs(sy) == 1)
        _, live, params = matcher.live(fn, {shape: 'pairs'})
        return (PairRule(left, right, strict, sx, sy, -slope, -constant-int(strict),
                         build.digest(src.encode())), live, params)
    except (ValueError, TypeError, OSError, SyntaxError, RecursionError):
        return None


def certificate(fn):
    """Re-extract the live function. No Python identifier or source text is spliced."""
    result = lower(fn)
    if not result or not result[1]():
        raise ValueError('unrecognized or stale pair function')
    rule = result[0]
    model = (build.ROOT/'Runtime.lean').read_text()
    pairs = build.RULES/'pairs'
    parts = [(build.ROOT/'Prelude.lean').read_text(), model.removeprefix('import Std'),
             'namespace Kernel', (pairs/'Model.lean').read_text(),
             (pairs/'Rule.lean').read_text(), (pairs/'Share.lean').read_text(), 'end Kernel']
    return '\n'.join(parts) + f"""
-- Python source SHA-256 {rule.source_hash}
open PairSource
def lhs : Term := {rule.left}
def rhs : Term := {rule.right}
def strict := {str(rule.strict).lower()}
def X (x : Int) := ({rule.sx} : Int)*x
def Y (y : Int) := ({rule.sy} : Int)*y
def cutoff (k : Int) := ({rule.scale} : Int)*k + ({rule.offset} : Int)

theorem translated (x y k : Int) :
    test lhs rhs strict x y k ↔ X x + Y y ≤ cutoff k := by
  simp only [test, lhs, rhs, strict, eval, X, Y, cutoff]
  split <;> simp_all <;> omega

theorem oneRow (x k : Int) (ys : List Int) :
    (ys.map (fun y => indicator lhs rhs strict x y k)).sum =
    Kernel.row (cutoff k) (ys.map Y) (X x) := by
  induction ys with
  | nil => simp [Kernel.row]
  | cons y ys ih =>
    have eqv := translated x y k
    simp only [List.map_cons, List.sum_cons, ih]
    simp [test, indicator, strict, Kernel.row, List.filter_cons] at eqv ⊢
    split <;> split <;> simp_all <;> omega

theorem port (xs ys : List Int) (k : Int) :
    source lhs rhs strict xs ys k =
      Kernel.count (cutoff k) (xs.map X) (ys.map Y) := by
  simp [source, oneRow, Kernel.count, Function.comp_def]

theorem sortedPort (xs ys order : List Int) (k : Int) (perm : (ys.map Y).Perm order) :
    source lhs rhs strict xs ys k =
    ((xs.map X).map fun x => below order (cutoff k - x)).sum := by
  rw [port]
  unfold Kernel.count
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [← ordered _ _ _ perm]
  unfold Kernel.row below
  have cmp : (fun y : Int => decide (x+y ≤ cutoff k)) =
      (fun y : Int => decide (y ≤ cutoff k-x)) := by
    funext y
    simp [show x+y ≤ cutoff k ↔ y ≤ cutoff k-x by omega]
  rw [cmp]

theorem histogramPort (xs ys : List Int) (k : Int) (a b : Bins)
    (ha : represents a (xs.map X)) (hb : represents b (ys.map Y)) :
    source lhs rhs strict xs ys k =
    weighted a (fun x => weighted b (fun y => price (cutoff k) (x+y))) := by
  rw [compressed _ _ _ _ ha hb]
  exact sortedPort xs ys _ k (List.Perm.refl _)

theorem sharedPort (xs ys : List Int) (k : Int) (width : Nat) :
    let r : Request := #[xs.map X, ys.map Y, [cutoff k]]
    Kernel.consume r (Kernel.prepare (Kernel.demand r).1 width) =
      (source lhs rhs strict xs ys k : Int) := by
  intro r
  have h : Kernel.consume r (Kernel.prepare (Kernel.demand r).1 width) = Kernel.fast r := rfl
  rw [h, Kernel.correct r rfl, port]
  rfl
#print axioms translated
#print axioms port
#print axioms sortedPort
#print axioms histogramPort
#print axioms sharedPort
"""


def verify(fn, lean='lean'):
    text = certificate(fn)
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/'Port.lean'
        path.write_text(text)
        run = subprocess.run([lean, '-j2', '-DwarningAsError=true', str(path)],
                             capture_output=True, text=True, timeout=90)
        if run.returncode:
            raise RuntimeError((run.stdout+run.stderr)[-2200:])
        build.validate(dict(statements=['translated', 'port', 'sortedPort', 'histogramPort', 'sharedPort'],
                            proofs=run.stdout.splitlines()))
    return build.digest(text.encode())
