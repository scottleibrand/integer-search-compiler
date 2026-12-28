"""Static template matching and live-function checks. Never import a scan target."""
import ast
import copy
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
    if (body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant)
            and type(body[0].value.value) is str):
        body = body[1:]

    # No capture of an outer/global name by a new local is allowed.
    local = set(names)
    for x in ast.walk(node):
        if isinstance(x, ast.Name) and isinstance(x.ctx, ast.Store):
            local.add(x.id)

    class Rename(ast.NodeTransformer):
        def visit_Name(self, x):
            if x.id in local:
                x.id = '$' + str(names.setdefault(x.id, len(names)))
            return x

    tree = Rename().visit(copy.deepcopy(ast.Module(body=body, type_ignores=[])))
    return len(a.args), ast.dump(tree)


# Apply only to SDK-defined templates with integer semantics. AST changes never
# affect the original callable or external plugin source contracts.
class Normalize(ast.NodeTransformer):
    def visit_Assign(self, n):
        if (len(n.targets)==1 and isinstance(n.targets[0],ast.Name)
                and isinstance(n.value,ast.BinOp) and isinstance(n.value.op,ast.Add)
                and isinstance(n.value.left,ast.Name) and n.value.left.id==n.targets[0].id):
            return self.generic_visit(ast.AugAssign(target=n.targets[0],op=ast.Add(),value=n.value.right))
        return n

    def visit_Call(self,n):
        self.generic_visit(n)
        if isinstance(n.func,ast.Name) and not n.keywords:
            if n.func.id=='range' and len(n.args) in (2,3):
                def literal(x,v):
                    return isinstance(x,ast.Constant) and type(x.value) is int and x.value==v
                if len(n.args)==3 and literal(n.args[2],1):
                    n.args.pop()
                if len(n.args)==2 and literal(n.args[0],0):
                    n.args.pop(0)
            if n.func.id=='sum' and len(n.args)==1 and isinstance(n.args[0],ast.ListComp):
                c=n.args[0]
                n.args[0]=ast.GeneratorExp(elt=c.elt,generators=c.generators)
        return n

    def visit_Compare(self,n):
        self.generic_visit(n)
        if len(n.ops)==1 and isinstance(n.ops[0],(ast.Gt,ast.GtE)):
            n.left,n.comparators[0]=n.comparators[0],n.left
            n.ops=[ast.Lt() if isinstance(n.ops[0],ast.Gt) else ast.LtE()]
        return n

    def visit_BinOp(self,n):
        self.generic_visit(n)
        if isinstance(n.op,(ast.Add,ast.Mult)) and ast.dump(n.left)>ast.dump(n.right):
            n.left,n.right=n.right,n.left
        return n


def normalized(node):
    if not shape(node):
        return None
    obj=copy.deepcopy(node)
    # Canonical argument names before ordering commutative terms.
    names={a.arg:'@'+str(i) for i,a in enumerate(obj.args.args)}
    for x in ast.walk(obj):
        if isinstance(x,ast.Name) and x.id in names:
            x.id=names[x.id]
    for a in obj.args.args:
        a.arg=names[a.arg]
    return 'normalized',shape(Normalize().visit(obj))


def match(node, templates):
    key=shape(node)
    return templates.get(key) or templates.get(normalized(node))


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
        matched = match(node, templates)
        if not matched:
            return None
        code = fn.__code__
        rebuilt = next(c for c in compile(tree, '<isc>', 'exec', dont_inherit=True).co_consts
                       if type(c) is CodeType and c.co_name == node.name)
        if signature(code) != signature(rebuilt):
            # CPython optimizes attribute access on module imports differently.
            # Require the same source node and a complete bytecode match in context.
            import tokenize
            with tokenize.open(code.co_filename) as stream:
                whole = ast.parse(stream.read())
            at_site = next(x for x in whole.body if isinstance(x, ast.FunctionDef)
                           and x.lineno == code.co_firstlineno)
            if ast.dump(at_site) != ast.dump(node):
                return None
            module = compile(whole, code.co_filename, 'exec', dont_inherit=True)
            original = next(c for c in module.co_consts if type(c) is CodeType and
                            c.co_name == code.co_name and c.co_firstlineno == code.co_firstlineno)
            if signature(code) != signature(original):
                return None
    except (OSError, SyntaxError, ValueError, TypeError, StopIteration):
        return None
    expected = {x.id: KNOWN[x.id] for x in ast.walk(node)
                if isinstance(x, ast.Name) and x.id in KNOWN}

    def unchanged():
        return (fn.__code__ is code and not fn.__defaults__ and not fn.__kwdefaults__
                and all(fn.__globals__.get(k, fn.__builtins__.get(k)) is v
                        for k, v in expected.items()))

    unchanged.bindings = sorted(expected)
    return matched, unchanged, tuple(a.arg for a in node.args.args)
