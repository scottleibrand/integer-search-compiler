"""Split column loops where a guard flips or an increasing address saturates.

Lower only straight-line row recurrences with immutable scalar bindings, early
returns, and shifted unit-stride reads of prior rows. Each path emits a whole
interval. A checked scalar pass validates all accesses on the identical input.
"""
import ast,textwrap
from itertools import product

class Unsupported(Exception):pass

def segmented(src,lower):
    body=ast.parse(textwrap.dedent(src)).body[0].body
    out=[]
    reads=[]
    values={}
    def add(indent,s):
        out.append('    '*indent+s)
    def varying(e):
        return any(isinstance(v,ast.Name) and v.id in {'c','prior',*values} for v in ast.walk(e))
    def uniform(e):
        if varying(e):raise Unsupported
        return lower.expr(e)
    def affine(e):
        if isinstance(e,ast.Name) and e.id=='c':return
        if isinstance(e,ast.BinOp) and isinstance(e.op,(ast.Add,ast.Sub)):
            affine(e.left)
            uniform(e.right)
            return
        raise Unsupported
    def expand(e,indent):
        if not varying(e):return uniform(e)
        if isinstance(e,ast.Name) and e.id in values:return values[e.id]
        if isinstance(e,ast.BinOp) and isinstance(e.op,(ast.Add,ast.Sub,ast.Mult)):
            op={ast.Add:'+',ast.Sub:'-',ast.Mult:'*'}[type(e.op)]
            return '('+expand(e.left,indent)+op+expand(e.right,indent)+')'
        if not isinstance(e,ast.Call) or len(e.args)!=2:raise Unsupported
        left,right=e.args
        if e.func.id in ('min','max'):
            return f'{e.func.id}({expand(left,indent)},{expand(right,indent)})'
        if e.func.id!='prior' or len(reads)>=3:raise Unsupported
        r=uniform(left)
        if isinstance(right,ast.Call) and right.func.id=='min':
            lim,x=right.args
            if not isinstance(lim,ast.Constant) or lim.value!=lower.g.width-1:raise Unsupported
            affine(x)
            base=f'min(WIDTH-1u,{lower.expr(x)})'
        else:
            affine(right)
            base=lower.expr(right)
        k=len(reads)
        reads.append(k)
        add(indent,f'const uint start{k}={base};')
        add(indent,f'const uint* ptr{k}=state+({r}%History)*WIDTH+start{k};')
        add(indent,f'if(start{k}<WIDTH-1u)endCol=min(endCol,v_c+WIDTH-start{k});')
        return f'ptr{k}[@{k}@]'
    def branch(items,indent):
        for node in items:
            if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name):
                if any(isinstance(v,ast.List) for v in ast.walk(node.value)):raise Unsupported
                key=node.targets[0].id
                if key in values or key in lower.names:raise Unsupported
                if varying(node.value):
                    values[key]=expand(node.value,indent)
                else:
                    add(indent,f'const uint v_{key}={uniform(node.value)};')
                    lower.names.add(key)
            elif isinstance(node,ast.If) and not node.orelse and len(node.body)==1 and isinstance(node.body[0],ast.Return):
                e=node.test
                if varying(e):
                    if not (isinstance(e,ast.Compare) and isinstance(e.left,ast.Name)
                            and e.left.id=='c' and isinstance(e.ops[0],ast.Lt)):
                        raise Unsupported
                    bound=uniform(e.comparators[0])
                    add(indent,f'if(v_c<{bound}){{')
                    add(indent+1,f'endCol=min(endCol,{bound});')
                else:add(indent,f'if({uniform(e)}){{')
                saved=len(reads)
                branch(node.body,indent+1)
                del reads[saved:]
                add(indent,'}')
            elif isinstance(node,ast.Return):
                val=expand(node.value,indent)
                used=[j for j in reads if f'@{j}@' in val]
                # Make every possible stride a literal so the vectorizer sees
                # only contiguous or broadcast loads in the innermost loop.
                for bits in product([0,1],repeat=len(used)):
                    v=val
                    for j,b in zip(used,bits):v=v.replace(f'@{j}@','u' if b else '0')
                    cond=' && '.join(f'(start{j}{"<" if b else "=="}WIDTH-1u)' for j,b in zip(used,bits))
                    if cond:add(indent,f'if({cond})')
                    # Offset the pointer before indexing. GCC can lose the
                    # unit stride when v_c+u is an unsigned 32-bit sum.
                    if any(bits):
                        add(indent+1,f'for(uint u=0;u<endCol-v_c;u++)(dst+v_c)[u]={v};')
                    else:
                        # Only broadcasts remain. Materialize the scalar
                        # inside its guard so the loop is a simple fill.
                        add(indent,'{')
                        add(indent+1,f'const uint fillValue={v};')
                        add(indent+1,'for(uint u=v_c;u<endCol;u++)dst[u]=fillValue;')
                        add(indent,'}')
                add(indent,'v_c=endCol;continue;')
            else:raise Unsupported
    try:branch(body,2)
    except Unsupported:return None
    return '''template<uint History=DEPTH>
inline void row_segments(uint v_i,const uint* __restrict v_a,uint v_t,
                         const uint* state,uint* __restrict dst){
    uint v_c=0;
    while(v_c<WIDTH){
        uint endCol=WIDTH;
'''+'\n'.join(out)+'''
    }
}
inline uint fast_case(uint i,const uint* a,uint* s){
    for(uint t=0;t<STEPS;t++)row_segments(i,a,t,s,s+(t%DEPTH)*WIDTH);
    return s[((STEPS-1)%DEPTH)*WIDTH+WIDTH-1];
}
'''
