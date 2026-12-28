"""Lower local factor scopes to two fixed elimination schedules."""
from functools import lru_cache
from math import prod
from .solve import schedule


def limbs(shape):
    # The count can equal the domain product, including an exact power of 2.
    return (prod(shape.sizes).bit_length()+63)//64


@lru_cache(maxsize=12)
def steps(shape, scoring):
    scopes = shape.terms if scoring else shape.gates
    return schedule(shape.sizes, scopes, None)


def select(shape, method, device, budget):
    if method not in ('auto','sparse','dense'):
        raise ValueError('method must be auto, dense or sparse')
    if method=='sparse' and device=='metal':
        raise ValueError('sparse elimination currently requires the CPU')
    if method!='auto':
        return method
    if device=='metal':
        return 'dense'
    raw = prod(shape.sizes)
    if len(shape.sizes)>64 or raw>=2**63:
        return 'sparse'
    # A full product with useful equivalences can still win on dense graphs.
    joined = sum(n for _,_,n in steps(shape,True))
    return 'sparse' if joined*8 < raw or joined<=budget<raw else 'dense'


def instructions_for(shape, scoring, order=None):
    """Compile input locations and message dependencies for each reduction.

    Kind 0 is a gate, 1 a score, 2 the table emitted by an earlier step.
    The last instruction joins constants and disconnected component results.
    """
    pending = [(int(score),idx,axes) for idx,(axes,_,score) in enumerate(shape.layout())
               if scoring or not score]
    indices, inputs, instructions = [], [], []

    def emit(i, remaining, args):
        instructions.append((i,len(indices),len(remaining),len(inputs),len(args)))
        indices.extend(remaining)
        for kind, index, scope in sorted(args):
            inputs.append((kind,index,len(indices),len(scope)))
            indices.extend(scope)

    for i,axes,_ in (steps(shape,scoring) if order is None else order):
        args = [item for item in pending if i in item[2]]
        pending = [item for item in pending if i not in item[2]]
        rest = tuple(j for j in axes if j!=i)
        emit(i,rest,args)
        pending.append((2,i,rest))
    if any(args[2] for args in pending):
        raise ValueError('unresolved factor')
    emit(len(shape.sizes),(),pending)

    return indices,inputs,instructions


def program(shape, scoring):
    indices,inputs,instructions = instructions_for(shape,scoring)

    def array(name, kind, rows):
        content = ',\n'.join('{'+','.join(map(str,row))+'}' for row in rows)
        return f'constexpr std::array<{kind},{len(rows)}> {name}={{{{\n{content}\n}}}};\n'
    name = 'scored' if scoring else 'feasible'
    return (f'namespace {name} {{\n' +
            f"constexpr std::array<uint,{len(indices)}> axes={{{','.join(map(str,indices))}}};\n" +
            array('inputs','Input',inputs) + array('steps','Step',instructions) +
            'constexpr Program program={axes.data(),inputs.data(),steps.data()};\n}\n')


def emit(shape):
    # Direct inputs are referenced by term index. Adjacent offsets bound each
    # range for exact comparisons on a rebind, including constant factors.
    starts = [offset for _,offset,_ in shape.layout()] + [shape.words]
    locations = f"constexpr std::array<uint,{len(starts)}> offsets={{{','.join(map(str,starts))}}};\n"
    return (locations + shape.setup(0,0) + f'constexpr uint limbs={limbs(shape)};\n' +
            program(shape,False) + program(shape,True))
