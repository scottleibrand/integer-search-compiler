"""Static leads for manual investigation. Never supplies an executable match."""
import ast


def _name(call):
    if not isinstance(call,ast.Call):
        return None
    return getattr(call.func,'id',None) or getattr(call.func,'attr',None)


def _body(node):
    """Walk one scope. Each nested function gets its own attribution."""
    stack=list(reversed(node.body))
    while stack:
        item=stack.pop()
        if isinstance(item,(ast.FunctionDef,ast.AsyncFunctionDef,ast.ClassDef,ast.Lambda)):
            continue
        yield item
        stack.extend(reversed(list(ast.iter_child_nodes(item))))


def _sites(tree, prefix=''):
    for node in ast.iter_child_nodes(tree):
        if isinstance(node,(ast.ClassDef,ast.FunctionDef,ast.AsyncFunctionDef)):
            name=prefix+node.name
            if isinstance(node,ast.ClassDef):
                methods={f.name:f for f in node.body if isinstance(f,ast.FunctionDef)}
                iterator=methods.get('__iter__')
                if (iterator and 'cardinality' not in methods and '__len__' not in methods
                        and any(isinstance(x,(ast.Yield,ast.YieldFrom)) for x in _body(iterator))
                        and any(_name(x)=='FiniteEnumeratedSets' for x in ast.walk(node))):
                    yield iterator,name+'.__iter__',iterator,'inherited-cardinality'
            else:
                for expr in _body(node):
                    tag=_pattern(expr)
                    if tag:
                        yield node,name,expr,tag
            yield from _sites(node,name+'.')
        elif isinstance(node,ast.stmt):
            yield from _sites(node,prefix)


def _pattern(expr):
    if isinstance(expr,ast.For):
        seen={_name(n) for n in ast.walk(expr.iter)}
        if seen.intersection({'set','unique'}) and any(
                _name(n)=='confusion_matrix' for n in _body(expr)):
            return 'threshold-sweep'
    if (isinstance(expr,ast.Call) and _name(expr)=='nC' and len(expr.args)==2
            and not expr.keywords):
        return 'possible-submultiset'
    if not isinstance(expr,ast.Call) or len(expr.args)!=1 or expr.keywords:
        return None
    arg=expr.args[0]
    if _name(expr)=='sum' and isinstance(arg,(ast.GeneratorExp,ast.ListComp)):
        if isinstance(arg.elt,ast.Constant) and type(arg.elt.value) is int and arg.elt.value==1:
            return 'count-by-iteration'
    if _name(expr)=='len' and (isinstance(arg,ast.ListComp) or _name(arg)=='list'):
        return 'materialized-count'
    return None


def opportunities(tree, path):
    for fn, name, expr, tag in _sites(tree):
        yield dict(file=str(path),line=expr.lineno,function=name,function_line=fn.lineno,
                   candidate=None,review_only=tag)
