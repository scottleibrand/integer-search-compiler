"""Export standalone Lean certificates from the same IR used for execution."""
import ctypes as C
from pathlib import Path
from .sparse import instructions_for


def source(*names):
    files = []
    for name in names:
        text = Path(__file__).with_name(name+'.lean').read_text()
        files.append('\n'.join(line for line in text.splitlines() if not line.startswith('import ')))
    return 'import Std\n'+'\n'.join(files)+'\nset_option maxRecDepth 8192\nset_option maxHeartbeats 12000000\n'


def grid(sizes, cut, bits, name='grid_ok'):
    # Grid.digits consumes least significant digits first.
    return (f'theorem {name} : Grid.accepts {list(reversed(sizes))} {cut} {bits} = true '
            ':= by decide +kernel\n')


def schedule(shape, scoring, order=None):
    if len(shape.terms)>4096:
        raise ValueError('certificate slot ID space exhausted')
    axes,refs,steps = instructions_for(shape,scoring,order)
    inputs = [(4096*int(is_score)+j,list(scope))
              for j,(scope,_,is_score) in enumerate(shape.layout()) if scoring or not is_score]
    ops = []
    for i,pos,n,start,k in steps:
        deps = [(4096*kind+j,axes[first:first+length]) for kind,j,first,length in refs[start:start+k]]
        ops.append((i,axes[pos:pos+n],deps))
    order = [i for i,*_ in steps[:-1]]
    return (f'def inputs : List Elimination.Slot := {inputs}\n'
            f'def emitted : List Elimination.Op := {ops}\n'
            f'theorem schedule_ok : Elimination.accepts {len(shape.sizes)} {order} inputs emitted '
            '= true := by decide +kernel\n'
            'theorem reads_ok : Dependencies.accepts [] emitted = true := by decide +kernel\n')


def signatures(shape, data, axis, scoring):
    size = shape.sizes[axis]
    rows = [[] for _ in range(size)]
    for scope,start,is_score in shape.layout():
        if axis not in scope or (is_score and not scoring):
            continue
        stride = shape.size(scope[scope.index(axis)+1:])
        for j,row in enumerate(rows):
            for k in range(start+j*stride,start+shape.size(scope),size*stride):
                row.extend(data[k:k+stride])
    return [tuple(row) for row in rows]


def grouping(shape, data, scoring, representatives):
    result = []
    for i,groups in enumerate(representatives):
        if groups == [(j,1) for j in range(shape.sizes[i])]:
            continue
        rows = signatures(shape,data,i,scoring)
        names = {}
        ids = []
        by_value = {}
        for j,row in enumerate(rows):
            if row not in names:
                name = f'slice{i}_{j}'
                names[row] = name
                result.append(f'def {name} : Grouping.Signature := {list(row)}')
            ids.append(names[row])
            by_value.setdefault(row,[]).append(j)
        blocks = []
        for j,num in groups:
            others = [k for k in by_value[rows[j]] if k!=j]
            blocks.append(f'⟨{j}, {num}, {others}⟩')
        result.append(f'def signatures{i} : List Grouping.Signature := ['+', '.join(ids)+']')
        result.append(f'def blocks{i} : List Grouping.Group := ['+', '.join(blocks)+']')
        result.append(f'theorem grouping{i} : Grouping.accepts signatures{i} blocks{i} = true := by decide +kernel')
    return '\n'.join(result)+'\n'


def native_model():
    return source('Batch','Elimination','Dependencies','Grouping','Incremental','Grid')


def bundle_native(certificates, limit=300_000):
    """Share identical model source and check byte-identical plans once per chunk."""
    head = native_model()
    current = {}
    size = 0
    for proof in certificates:
        if not proof.startswith(head):
            raise ValueError('unexpected native certificate prefix')
        body = proof[len(head):]
        if not body.strip():
            raise ValueError('empty native certificate')
        if body in current:
            continue
        if current and size+len(body)>limit:
            yield head+''.join(current.values())
            current = {}
            size = 0
        name = f'Case{len(current)}'
        current[body] = f'namespace {name}\n{body}\nend {name}\n'
        size += len(body)
    if current:
        yield head+''.join(current.values())


def native_certificate(session, scoring, merge):
    shape = session._shape
    export = session._lib.export_groups
    export.argtypes = [C.POINTER(C.c_int64),C.c_uint,C.c_uint,C.POINTER(C.c_uint)]
    export.restype = C.c_int
    at = len(shape.sizes)
    layout = (C.c_uint*(at+2*sum(shape.sizes)))()
    if export(session._table,scoring,merge,layout):
        raise RuntimeError('cannot export partition')
    groups = []
    for i,n in enumerate(shape.sizes):
        groups.append([(layout[at+2*j],layout[at+2*j+1]) for j in range(layout[i])])
        at += 2*n
    text = native_model()
    bits = 64*session._limbs if session.method=='sparse' else 63
    text += grid(shape.sizes,len(shape.sizes)-shape.prefix(64),bits)
    if session._gpu and session._fits:
        text += grid(shape.sizes,len(shape.sizes)-shape.prefix(4096),32,'metal_ok')
    if session.method=='sparse':
        text += schedule(shape,scoring)
    return text + grouping(shape,session._table,scoring,groups)


def python_certificate(plan, scoring):
    from .codegen import Shape
    from .solve import quotient, schedule as order_for
    if plan.limits:
        plan._bits()
        cut = plan.stats['split']
        code = [source('Batch','Packed','Grid'),grid(plan.sizes,len(plan.sizes)-cut,plan.candidates.bit_length())]
        rules = [r.terms for r in plan.limits]
        if scoring and all(not f.axes or f.axes[-1]<cut or f.axes[0]>=cut for f in plan.scores):
            rules.append(plan.scores)
        for i,terms in enumerate(rules):
            axes = [list(f.axes) for f in terms]
            ids = list(range(len(terms)))
            left = [j for j in ids if not axes[j] or axes[j][-1]<cut]
            right = [j for j in ids if axes[j] and axes[j][0]>=cut]
            code.append(f'def rule{i} : Packed.Split := ⟨{ids}, {left}, {right}⟩')
            code.append(f'theorem split{i} : Packed.fits ⟨{axes}, [], []⟩ {cut} rule{i} = true := by decide +kernel')
        return '\n'.join(code)+'\n'
    terms = (plan.scores if scoring else ()) + plan.gates
    shape = Shape(plan.sizes,tuple(f.axes for f in plan.scores) if scoring else (),
                  tuple(f.axes for f in plan.gates))
    sizes, text = shape.sizes, source('Batch','Elimination','Dependencies','Grouping','Grid')
    text += grid(sizes,0,plan.candidates.bit_length())
    if plan.merge:
        reps, weights, _ = quotient(sizes,terms)
        groups = [list(zip(r,w)) for r,w in zip(reps,weights)]
        data = [a for f in terms for a in f.values]
        text += grouping(shape,data,scoring,groups)
        sizes = tuple(map(len,reps))
        # Python elimination inserts one additional unary multiplicity factor
        # per compressed axis. These have their own final consumers.
        counts = tuple((i,) for i,n in enumerate(sizes) if n<shape.sizes[i])
        shape = Shape(sizes,shape.scores,shape.gates+counts)
    order = order_for(sizes,shape.terms,plan.budget)
    return text + schedule(shape,scoring,order)
