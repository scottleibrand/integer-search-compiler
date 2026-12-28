"""Static template matching and live-function checks. Never import a scan target."""
import ast
import inspect
from itertools import combinations
import textwrap
from types import CodeType, FunctionType

KNOWN = {"range": range, "sum": sum, "combinations": combinations, "len": len,
         "min": min, "max": max, "abs": abs, "int": int}


def shape(node):
    """Alpha-normalize positional parameters and simple locals. Preserve aliasing."""
    if not isinstance(node, ast.FunctionDef):
        return None
    a = node.args
    if (node.decorator_list or a.vararg or a.kwarg or a.kwonlyargs or a.defaults
            or a.posonlyargs or getattr(node, "type_params", ())):
        return None
    names = {p.arg: i for i, p in enumerate(a.args)}
    body = node.body
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant
                                                           ) and type(body[0].value.value) is str:
        body = body[1:]

    # No capture of an outer/global name by a new local is allowed.
    local = set(names)
    for x in ast.walk(node):
        if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store):
            local.add(x.id)
    import copy

    class Rename(ast.NodeTransformer):
        def visit_Name(self, x):
            if x.id in local:
                x.id = '$' + str(names.setdefault(x.id, len(names)))
            return x

    tree = Rename().visit(copy.deepcopy(ast.Module(body=body, type_ignores=[])))
    return len(a.args), ast.dump(tree)


def signature(code):
    # Ignore source locations and qualified names, including those of generators.
    constants = tuple(signature(x) if isinstance(x, CodeType) else (type(x), repr(x))
                      for x in code.co_consts)
    return (code.co_code, constants, code.co_names, code.co_varnames, code.co_freevars,
            code.co_cellvars, code.co_argcount, code.co_kwonlyargcount,
            code.co_posonlyargcount, getattr(code, "co_exceptiontable", b""))


def live(fn, templates):
    if type(fn) is not FunctionType or fn.__closure__ or fn.__defaults__ or fn.__kwdefaults__:
        return None
    try:
        src = textwrap.dedent(inspect.getsource(fn))
        tree = ast.parse(src)
        [node] = tree.body
        key = shape(node)
        if key not in templates:
            return None
        code = fn.__code__
        rebuilt = next(c for c in compile(tree, '<isc>', 'exec', dont_inherit=True).co_consts
                       if type(c) is CodeType and c.co_name == node.name)
        if signature(code) != signature(rebuilt):
            return None
    except (OSError, SyntaxError, ValueError, TypeError, StopIteration):
        return None
    expected = {x.id: KNOWN[x.id] for x in ast.walk(node)
                if isinstance(x, ast.Name) and x.id in KNOWN}

    def unchanged():
        return (fn.__code__ is code and not fn.__defaults__ and not fn.__kwdefaults__
                and all(fn.__globals__.get(k, fn.__builtins__.get(k)) is v
                        for k, v in expected.items()))

    return templates[key], unchanged, tuple(a.arg for a in node.args.args)
