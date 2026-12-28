"""Lower a small integer expression language to exact or projected Python code."""
from ast import parse, Name, Constant, BinOp, UnaryOp, USub, Add, Sub, Mult, Pow, FloorDiv, Mod, BitAnd, Call
from functools import lru_cache
from math import isqrt, lcm, prod

def prime(p):
    return type(p) is int and 2<=p<=10**7 and all(p%d for d in range(2,isqrt(p)+1))

class Factored:
    """Positive integer supplied in prime coordinates. No factoring on entry."""
    def __init__(self, powers):
        if any(not prime(p) or type(e) is not int or e<0 for p,e in powers.items()):
            raise ValueError("expected primes <= 10^7 and nonnegative powers")
        self.powers=tuple(sorted(powers.items()))
    def residue(self,m):
        z=1%m
        for p,e in self.powers:z=z*pow(p,e,m)%m
        return z
    def exact(self):
        return prod(p**e for p,e in self.powers)
    def val(self,p,k):
        return min(k,dict(self.powers).get(p,0))

def vp(x,p,k):
    if not x:return k
    v=0
    while v<k and x%p==0:
        x//=p
        v+=1
    return v

def tree(src):
    """Canonical tuples make common subexpressions shareable."""
    def cv(t):
        if isinstance(t,Name) and t.id in ('x','y'):return (t.id,)
        if isinstance(t,Constant) and type(t.value) is int:return ('lit',t.value)
        if isinstance(t,UnaryOp) and isinstance(t.op,USub):return ('-',('lit',0),cv(t.operand))
        if isinstance(t,Call) and isinstance(t.func,Name) and t.func.id=='abs' and len(t.args)==1 and not t.keywords:
            return ('abs',cv(t.args[0]))
        if isinstance(t,BinOp):
            op={Add:'+',Sub:'-',Mult:'*',Pow:'**',FloorDiv:'//',Mod:'%',BitAnd:'&'}.get(type(t.op))
            a,b=cv(t.left),cv(t.right)
            if op in ('+','-','*'):return (op,a,b)
            if op and b[0]=='lit' and (b[1]>0 or b[1]==0 and op in ('**','&')):
                return (op,a,b[1])
        raise ValueError('outside the supported pure integer language')
    return cv(parse(src,mode='eval').body)

class Program:
    """Query forms ('exact',expr), ('mod',expr,m), ('vp',expr,p,cap).
    Values are mathematical integers. All source expressions must be pure."""
    def __init__(self,queries,cache=0):
        self.needs={}
        self.inputs=[]
        code=[]
        def line(expr):
            v=f't{len(code)}'
            code.append(f'    {v} = {expr}')
            return v
        def leaf(name,mode):
            if mode[0]=='vp':
                key=(name,*mode)
            else:
                key=(name,'value')
                m=mode[1] if mode[0]=='mod' else 0
                self.needs[name]=lcm(self.needs.get(name,1),m)
            if key not in self.inputs:self.inputs.append(key)
            return f'a{self.inputs.index(key)}'
        @lru_cache(None)
        def lower(t,mode):
            op=t[0]
            if mode[0]=='vp':
                _,p,k=mode
                if op in ('x','y'):return leaf(op,mode)
                if op=='lit':return str(vp(t[1],p,k))
                if op=='*':return line(f'min({k},{lower(t[1],mode)}+{lower(t[2],mode)})')
                if op=='**':return line(f'min({k},{lower(t[1],mode)}*{t[2]})')
                return line(f'_v({lower(t,("mod",p**k))},{p},{k})')
            m=mode[1] if mode[0]=='mod' else 0
            def wrap(text):
                return line(f'({text})%{m}' if m else text)
            if op in ('x','y'):
                var=leaf(op,mode)
                return wrap(var) if m else var
            if op=='lit':return str(t[1]%m if m else t[1])
            if op in ('+','-','*'):
                return wrap(f'{lower(t[1],mode)}{op}{lower(t[2],mode)}')
            if op=='**':
                a=lower(t[1],mode)
                return line(f'pow({a},{t[2]},{m})' if m else f'{a}**{t[2]}')
            if op=='//':
                a=lower(t[1],('mod',m*t[2]) if m else ('exact',))
                return line(f'{a}//{t[2]}')
            if op in ('%','&'):
                d=t[2] if op=='%' else 1<<t[2].bit_length()
                return wrap(f'{lower(t[1],("mod",d))}{op}{t[2]}')
            if op=='abs':return wrap(f'abs({lower(t[1],("exact",))})')
            raise AssertionError(op)
        results=[]
        for fn,src,*params in queries:
            if not (fn=='exact' and not params or fn=='mod' and len(params)==1 and
                    type(params[0]) is int and params[0]>0 or fn=='vp' and len(params)==2 and
                    prime(params[0]) and type(params[1]) is int and 0<=params[1]<=1024):
                raise ValueError('bad query')
            results.append(lower(tree(src),(fn,*params)))
        args=','.join(f'a{i}' for i in range(len(self.inputs)))
        self.source='\n'.join([f'def run({args}):',*code,'    return ('+''.join(v+',' for v in results)+')'])
        env={'__builtins__':{},'pow':pow,'abs':abs,'min':min,'_v':vp}
        # Only generated identifiers, operators and integer literals reach exec.
        exec(self.source,env)
        self.run=lru_cache(maxsize=cache)(env['run']) if cache else env['run']
    def __call__(self,x,y=0):
        args=[]
        for name,mode,*rest in self.inputs:
            z=x if name=='x' else y
            if type(z) not in (int,Factored):raise TypeError(name)
            if mode=='vp':
                args.append(z.val(*rest) if type(z) is Factored else vp(z,*rest))
            else:
                m=self.needs[name]
                if type(z) is Factored:z=z.residue(m) if m else z.exact()
                elif m:z%=m
                args.append(z)
        return self.run(*args)

def specialize(queries, direct, samples, cache=512):
    """Select once for a workload. direct is the caller's trusted pure implementation.
    Samples are argument tuples. Equivalence rests on using the same computation
    in direct and the query specification. Samples catch errors but are no proof."""
    from statistics import median
    from time import perf_counter_ns
    if not samples:
        raise ValueError("supply representative argument tuples")
    candidates={'direct':direct}
    try:
        candidates['projected']=Program(queries)
        if cache:candidates['cached']=Program(queries,cache)
    except ValueError:
        return direct,'unhandled',{}
    expect=[direct(*args) for args in samples]
    times={}
    for name,fn in candidates.items():
        runs=[]
        for _ in range(3):
            if name=="cached":fn.run.cache_clear()
            t=perf_counter_ns()
            actual=[fn(*args) for args in samples]
            runs.append(perf_counter_ns()-t)
            if actual!=expect:raise ValueError('query mismatch')
        times[name]=median(runs)
    winner=min(times,key=times.get)
    return candidates[winner],winner,times
