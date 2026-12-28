"""One finite integer map / recurrence frontend with C++ and Metal backends."""
import ast,inspect,textwrap
if __package__:
    from .segments import segmented
else:
    from segments import segmented
from dataclasses import dataclass

@dataclass(frozen=True)
class Grid:
    cases:int
    words:int
    steps:int=1
    width:int=1
    depth:int=1
    def __post_init__(self):
        vals=(self.cases,self.words,self.steps,self.width,self.depth)
        if not all(type(v) is int and 1<=v<2**31 for v in vals):raise ValueError('dimensions')
        if self.depth>self.steps or self.cases*self.width*self.depth>=2**28:
            raise ValueError('state budget')
        if self.steps==1 and self.width!=1:raise ValueError('map width')

ops={ast.Add:('+','checked_add'),ast.Sub:('-','checked_sub'),ast.Mult:('*','checked_mul'),ast.FloorDiv:('/','divide'),
     ast.Mod:('%','rem'),ast.RShift:('>>','shr'),ast.LShift:('<<','shl'),
     ast.BitAnd:('&',None),ast.BitOr:('|',None),ast.BitXor:('^',None)}
cmp={ast.Eq:'==',ast.NotEq:'!=',ast.Gt:'>',ast.Lt:'<',ast.GtE:'>=',ast.LtE:'<='}

class Lower:
    """Generated fast paths require a successful checked pass on the identical immutable input."""
    def __init__(self,g,check):
        self.g=g
        self.check=check
        self.loop_vars=set()
        self.names={'i','t','c'} if g.steps>1 else {'i'}
        self.arrays={'a':g.words}
    def index(self,s,n):
        return f'idx({s},{n}u)' if self.check else s
    def expr(self,n):
        e=self.expr
        if isinstance(n,ast.Constant) and type(n.value) is int and 0<=n.value<2**32:
            return str(n.value)+'u'
        if isinstance(n,ast.Name) and n.id in self.names:return 'v_'+n.id
        if isinstance(n,ast.Subscript) and isinstance(n.value,ast.Name):
            name=n.value.id
            if name not in self.arrays:raise ValueError('unknown array')
            return f'v_{name}[{self.index(e(n.slice),self.arrays[name])}]'
        if isinstance(n,ast.BinOp):
            sym,guard=ops[type(n.op)]
            a,b=e(n.left),e(n.right)
            if self.check and guard:return f'{guard}({a},{b})'
            return f'({a} {sym} {b})'
        if isinstance(n,ast.Compare) and len(n.ops)==1:
            return f'uint({e(n.left)} {cmp[type(n.ops[0])]} {e(n.comparators[0])})'
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and len(n.args)==2 and not n.keywords:
            x,y=map(e,n.args)
            if n.func.id in ('min','max'):return f'{n.func.id}({x},{y})'
            if n.func.id=='prior' and self.g.steps>1:
                if self.check:return f'past(state,v_t,{x},{y})'
                return f'state[({x}%DEPTH)*WIDTH+{y}]'
        raise ValueError('unsupported expression '+ast.dump(n))
    def body(self,items,depth=0):
        text=[]
        def line(s):text.append('    '*(depth+1)+s)
        def nested(items):
            saved=self.names.copy()
            text.extend(self.body(items,depth+1))
            self.names=saved
        for n in items:
            if isinstance(n,ast.Assign) and len(n.targets)==1:
                dest=n.targets[0]
                if isinstance(dest,ast.Name):
                    key=dest.id
                    if key in self.arrays or key in self.loop_vars or key in ('i','t','c','a','prior','min','max','range'):
                        raise ValueError('reserved binding')
                    v=n.value
                    if isinstance(v,ast.BinOp) and isinstance(v.op,ast.Mult) and isinstance(v.left,ast.List):
                        if depth or key in self.names or len(v.left.elts)!=1 or not isinstance(v.right,ast.Constant):
                            raise ValueError('only top-level fixed local arrays')
                        size=v.right.value
                        if type(size) is not int or not 1<=size<=128:raise ValueError('array size')
                        init=self.expr(v.left.elts[0])
                        self.arrays[key]=size
                        line(f'uint v_{key}[{size}]={{'+','.join([init]*size)+'};')
                    else:
                        rhs=self.expr(v)
                        prefix='' if key in self.names else 'uint '
                        self.names.add(key)
                        line(f'{prefix}v_{key}={rhs};')
                elif isinstance(dest,ast.Subscript) and isinstance(dest.value,ast.Name) and dest.value.id!='a':
                    line(f'{self.expr(dest)}={self.expr(n.value)};')
                else:raise ValueError('writes must be local')
            elif isinstance(n,ast.If):
                line('if('+self.expr(n.test)+'){')
                nested(n.body)
                if n.orelse:
                    line('}else{')
                    nested(n.orelse)
                line('}')
            elif isinstance(n,ast.For) and not n.orelse and isinstance(n.target,ast.Name):
                it=n.iter
                if not (isinstance(it,ast.Call) and isinstance(it.func,ast.Name) and it.func.id=='range'
                        and not it.keywords and len(it.args) in (1,2)):raise ValueError('bounded range only')
                name=n.target.id
                if name in self.arrays or name in self.names or name in ('t','c','range','min','max','prior'):raise ValueError('loop binding')
                stop=self.expr(it.args[-1])
                start=self.expr(it.args[0]) if len(it.args)>1 else '0u'
                var='v_'+name
                # Python evaluates the range endpoints once.
                line('{')
                line('const uint end_'+name+'='+stop+';')
                line(f'for(uint {var}={start}; {var}<end_{name}; ++{var})'+'{')
                self.names.add(name);self.loop_vars.add(name)
                nested(n.body)
                self.names.remove(name);self.loop_vars.remove(name)
                line('}}')
            elif isinstance(n,ast.Return):
                line('return '+self.expr(n.value)+';')
            else:raise ValueError('unsupported statement '+ast.dump(n))
        return text
    def emit(self,src):
        tree=ast.parse(textwrap.dedent(src))
        if len(tree.body)!=1 or not isinstance(tree.body[0],ast.FunctionDef):raise ValueError('one function')
        f=tree.body[0]
        args=['i','a'] if self.g.steps==1 else ['i','a','t','c','prior']
        if (f.decorator_list or f.args.defaults or f.args.kwonlyargs or f.args.posonlyargs or f.args.kwarg or
            f.args.vararg or [v.arg for v in f.args.args]!=args or not isinstance(f.body[-1],ast.Return)):
            raise ValueError('job signature or return')
        return '\n'.join(self.body(f.body))

_CHECKS='''
static uint idx(uint i,uint n){if(i>=n)throw std::range_error("index");return i;}
static uint tight(uint64_t x){if(x>UINT32_MAX)throw std::range_error("overflow");return uint(x);}
static uint checked_add(uint x,uint y){return tight(uint64_t(x)+y);}
static uint checked_sub(uint x,uint y){return tight(uint64_t(x)-y);}
static uint checked_mul(uint x,uint y){return tight(uint64_t(x)*y);}
static uint shr(uint x,uint y){return x>>idx(y,32);}
static uint shl(uint x,uint y){return tight(uint64_t(x)<<idx(y,32));}
static uint divide(uint x,uint y){if(!y)throw std::range_error("div");return x/y;}
static uint rem(uint x,uint y){if(!y)throw std::range_error("rem");return x%y;}
'''

def emit(fn,grid,split=True):
    return emit_source(inspect.getsource(fn),grid,split)

def emit_source(src,grid,split=True):
    g=grid
    fast=Lower(g,False).emit(src)
    checked=Lower(g,True).emit(src)
    const=f"""#define CASES {g.cases}u
#define STEPS {g.steps}u
#define DEPTH {g.depth}u
#define WIDTH {g.width}u
#define WORDS {g.words}u
#define STRIDE (WIDTH*DEPTH)
"""
    cpu=const+_CHECKS+'''static uint maxLag=0;
static uint past(const uint* s,uint t,uint r,uint c){
    if(r>=t || t-r>=DEPTH)throw std::range_error("history bound");
    maxLag=std::max(maxLag,t-r);
    return s[(r%DEPTH)*WIDTH+idx(c,WIDTH)];
}
'''
    sliced=segmented(src,Lower(g,False)) if split and g.steps>1 else None
    for name,body in [('safe',checked),('fast',fast)]:
        if sliced and name=='fast':
            cpu+=sliced
            name='plain'
        cpu+=f'inline uint {name}(uint v_i,const uint* v_a,uint v_t,uint v_c,const uint* state){{\n{body}\n}}\n'
        cpu+=f'inline uint {name}_case(uint i,const uint* a,uint* s){{\n'
        if g.steps>1:
            cpu+=f"""    for(uint t=0;t<STEPS;t++)
        for(uint c=0;c<WIDTH;c++)s[(t%DEPTH)*WIDTH+c]={name}(i,a,t,c,s);
    return s[((STEPS-1)%DEPTH)*WIDTH+WIDTH-1];
"""
        else:cpu+=f'    return {name}(i,a,0,0,s);\n'
        cpu+='}\n'
    if not sliced:cpu+='\n#define plain_case fast_case\n'
    metal='#include <metal_stdlib>\nusing namespace metal;\n'+const+'''
inline uint cell(uint v_i,device const uint* v_a,uint v_t,uint v_c,device const uint* state){
'''+fast+'''
}
kernel void evaluate(device const uint* a [[buffer(0)]],device uint* out [[buffer(1)]],
                     device uint* work [[buffer(2)]],
'''
    if g.steps==1:
        metal+='''                     uint i [[thread_position_in_grid]]){
    out[i]=cell(i,a,0,0,work);
}
'''
    else:
        metal+='''                     uint i [[threadgroup_position_in_grid]],
                     uint lane [[thread_index_in_threadgroup]],uint lanes [[threads_per_threadgroup]]){
    device uint* s=work+i*STRIDE;
    for(uint t=0;t<STEPS;t++){
        for(uint c=lane;c<WIDTH;c+=lanes)s[(t%DEPTH)*WIDTH+c]=cell(i,a,t,c,s);
        threadgroup_barrier(mem_flags::mem_device);
    }
    if(!lane)out[i]=s[((STEPS-1)%DEPTH)*WIDTH+WIDTH-1];
}
'''
    return cpu,metal
