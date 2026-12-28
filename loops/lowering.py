"""Compile one bounded, pure, nested divisibility search. No user code execution."""
from dataclasses import dataclass
import ast
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from views import tree,prime
if __package__:
    from .schedules import ifma, progression
else:
    from schedules import ifma, progression

def affine(t):
    op=t[0]
    if op=='lit':return 0,t[1]
    if op=='x':return 1,0
    if op in ['+','-','*']:
        a,b=affine(t[1])
        c,d=affine(t[2])
        if op=='+':return a+c,b+d
        if op=='-':return a-c,b-d
        if not a*c:return a*d+b*c,b*d
    raise ValueError('expected an affine integer expression in x')

def constant(node,j):
    if isinstance(node,ast.Name) and node.id=='j':return j
    if isinstance(node,ast.Constant) and type(node.value) is int and 0<=node.value<=2**32:return node.value
    if isinstance(node,ast.BinOp):
        x,y=constant(node.left,j),constant(node.right,j)
        if isinstance(node.op,ast.Add):z=x+y
        elif isinstance(node.op,ast.Mult):z=x*y
        elif isinstance(node.op,ast.LShift) and y<32:z=x<<y
        elif isinstance(node.op,ast.Pow) and y<32:z=x**y
        else:raise ValueError('unknown shift formula')
        if z<2**32:return z
    raise ValueError('shift outside 32-bit range')

@dataclass(frozen=True)
class Scan:
    scale:int
    bias:int
    shifts:tuple
    power:int
    need:int
    selection:str="fixed"

    @property
    def mask(self):return (1<<len(self.shifts))-1

    def window(self,primes):
        """Use local uint64 offsets from an arbitrary two-word starting index."""
        if __package__:
            from .variable import VariablePlan
        else:
            from variable import VariablePlan
        return VariablePlan(self,primes)

    def plan(self,primes):
        if self.selection!="fixed":
            return self.window(primes)
        if not primes or any(not prime(p) or p==2 for p in primes):
            raise ValueError('expected nonempty odd prime domain')
        return Plan(self,tuple(p**self.power for p in primes))

def parse(src):
    """Match the whole AST, leaving only four typed holes. Reject extra effects."""
    t=ast.parse(src)
    if ast.get_docstring(t) is not None:t.body.pop(0)
    try:
        outer=t.body[0].body[0]
        body=outer.body
        # Recognize only these exact, side-effect-free list selectors. Both
        # the selector and the candidate tuple must match the same signature.
        selector=ast.dump(body[1].iter)
        selection="fixed"
        for spelling,variables,mode in (
            ("primes[:stop]","x,valid,stop","prefix"),
            ("primes[group]","x,valid,group","groups"),
            ("primes[group][:stop]","x,valid,group,stop","group_prefix")):
            if selector==ast.dump(ast.parse(spelling,mode="eval").body):
                target=ast.parse(variables+"=record").body[0].targets[0]
                if ast.dump(outer.target)!=ast.dump(target):
                    raise ValueError("candidate fields do not match prime selection")
                outer.target=ast.parse("x,valid=record").body[0].targets[0]
                body[1].iter=ast.Name("primes",ast.Load())
                selection=mode
                break
        loop=body[1].body[0]
        count=loop.iter.args[0]
        mod=loop.body[0].test.left
        exp=mod.right.right
        query=mod.left.left
        target=mod.left.right
        need=body[2].test.comparators[0]
        only=lambda n:isinstance(n,ast.Constant) and type(n.value) is int
        if not (only(count) and only(need) and only(exp) and
                1<=need.value<=count.value<=30 and 1<=exp.value<=4):
            raise ValueError('unsupported bounds')
        a,b=affine(tree(ast.unparse(query)))
        shifts=tuple(constant(target,i) for i in range(count.value))
        if not (0<a<2**32 and 0<=b<2**32):
            raise ValueError('affine coefficients outside domain')
        loop.iter.args[0]=ast.Name('COUNT',ast.Load())
        mod.right.right=ast.Name('POWER',ast.Load())
        mod.left.left=ast.Name('AFFINE',ast.Load())
        mod.left.right=ast.Name('SHIFT',ast.Load())
        body[2].test.comparators[0]=ast.Name('MINIMUM',ast.Load())
    except (AttributeError,IndexError,TypeError) as e:
        raise ValueError('unsupported loop') from e
    skeleton=ast.parse('''
def scan(candidates, primes):
    for x, valid in candidates:
        mask=0
        for p in primes:
            for j in range(COUNT):
                if (AFFINE-SHIFT)%(p**POWER)==0:
                    mask |= 1<<j
        if (mask&valid).bit_count()>=MINIMUM:
            yield x,mask
''')
    if ast.dump(t)!=ast.dump(skeleton):raise ValueError('unsupported loop shape or effects')
    return Scan(a,b,shifts,exp.value,need.value,selection)

class Plan:
    """Compile modular tests to a lookup prefix and a power-of-two suffix."""
    def __init__(self,spec,qs):
        self.spec=spec
        if max(qs)>2**31-1 or tuple(sorted(set(qs)))!=qs:
            raise ValueError('moduli must be strictly increasing and below 2^31')
        self.qs=qs
        # Recognize consecutive powers of two. Other shifts retain exact LUTs.
        first=spec.shifts[0]
        self.fast=first>0 and first&(first-1)==0 and all(
            t==first<<i for i,t in enumerate(spec.shifts))
        self.start=first.bit_length()-1
        self.split=sum(q<=max(spec.shifts) or not self.fast for q in qs)
        length=sum(qs[:self.split])
        if length>8_000_000:raise ValueError('residue table outside budget')
        # One bit index per slot when possible. Collisions require full OR masks.
        self.index=all(len({s%q for s in spec.shifts})==len(spec.shifts)
                       for q in qs[:self.split])
        self.lookup=[]
        self.rows=[]
        # Fold three bytes into a shared value only when the larger
        # unreduced coefficients still fit in every Metal accumulator.
        low_max=spec.scale*(2**24-1)+spec.bias
        self.pack_low=True
        for i,q in enumerate(qs):
            off=len(self.lookup)
            if i<self.split:
                buf=[31 if self.index else 0]*q
                for j,s in enumerate(spec.shifts):
                    if self.index:buf[s%q]=j
                    else:buf[s%q]|=1<<j
                self.lookup.extend(buf)
            # Both targets reduce affine(x) modulo q. CPU reduces x first.
            w=tuple((spec.scale<<(8*j))%q for j in range(8))
            bias=spec.bias%q
            if bias+255*sum(w)>2**32-1:
                raise ValueError('Metal byte dot product needs a wider accumulator')
            if low_max+255*sum(w[3:])>=2**32:
                self.pack_low=False
            if spec.scale*(q-1)+spec.bias>=2**32:
                raise ValueError('CPU affine residue exceeds 32 bits')
            self.rows.append((q,(1<<32)//q,*w,off if i<self.split else 0,bias))
        if len(qs)*48>65536:raise ValueError('constant buffer too large')

    def period(self, valid=None, *, budget=200_000, max_parts=1):
        """Exact counts and witnesses over one complete residue period."""
        from finite.coverage import period_summary
        return period_summary(self, valid, budget, max_parts=max_parts)

    def certificates(self, *, period=False, valid=None):
        yield self.certificate()
        if period:
            yield self.period_certificate(valid)

    def period_certificate(self,valid=None):
        """Certify independence of the period and the union row reductions."""
        root=Path(__file__).resolve().parent.parent/'finite'
        pre=(root/'Period.lean').read_text()
        coverage=(root/'Coverage.lean').read_text().removeprefix('import Std')
        text = (pre+coverage+'\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n'
                f'theorem independent_period : Period.independent {list(self.qs)} = true '
                ':= by decide +kernel\n')

        from finite.coverage import period_rows
        valid,rows,reps=period_rows(self,valid)
        s=self.spec
        code=[text]
        for i,(q,row,rep) in enumerate(zip(self.qs,rows,reps,strict=True)):
            facts=[f'decide (0 < {q})']
            for j,shift in enumerate(s.shifts):
                if valid >> j & 1:
                    roots=[r for m,r in rep.items() if m >> j & 1]
                    if len(roots)>1:
                        raise ArithmeticError('target hit by distinct residue classes')
                    root=f'(some {roots[0]})' if roots else 'none'
                    facts.append(f'Period.validRoot {q} {s.scale} {s.bias} {shift} {root}')
            for m,w in row.items():
                if m:
                    facts.append(f'decide ({w} = Nat.gcd {q} {s.scale})')
            facts.append(f'decide ({sum(row.values())} = {q})')
            code.append(f'theorem roots{i} : ['+', '.join(facts)+'].all id = true := by decide +kernel')
        return '\n'.join(code)+'\n'

    def certificate(self):
        """Validate emitted dot weights, bounds, reciprocal and all live lookup bits."""
        s=self.spec
        code=[Path(__file__).with_name('Scan.lean').read_text(),'open ScanProof',
              'set_option maxRecDepth 8192', 'set_option maxHeartbeats 4000000',
              f'def targets : List ℕ := {list(s.shifts)}']
        for i,row in enumerate(self.rows):
            q,inv,*w,off,bias=row
            code.append(f'theorem row{i} : validRow {s.scale} {s.bias} {q} {inv} {bias} '
                        f'{w} = true := by decide +kernel')
            if self.pack_low:
                code.append(f'theorem packed{i} : packedFits {s.scale} {s.bias} {w} '
                            '= true := by decide +kernel')
            if i<self.split:
                pairs=[]
                for r,v in enumerate(self.lookup[off:off+q]):
                    if self.index:
                        if v<31:
                            pairs.append((v,r))
                    else:
                        while v:
                            low=v&-v
                            pairs.append((low.bit_length()-1,r))
                            v-=low
                code.append(f'theorem table{i} : lookupOK {q} targets {pairs} = true := by decide +kernel')
            else:
                code.append(f'theorem powers{i} : targets.zipIdx.all (fun a => '
                            f'decide (a.1 = 2^({self.start}+a.2) ∧ a.1 < {q})) = true := by decide +kernel')
        return '\n'.join(code)+'\n'

    def lookup_code(self):
        return ('1u<<lut[t[k].offset+r]' if self.index else 'lut[t[k].offset+r]')

    def bit_code(self):
        if not self.fast:return '0u'
        return f'((r & (r-1u))==0u ? (r >> {self.start}u) : 0u)'

    def cpu(self):
        s=self.spec
        vector, vector_call = ifma(self)
        regular, regular_call = progression(self)
        # No floating-point reciprocal. x is uint64, q is odd, and q<2^31.
        # The floor reciprocal can underestimate the quotient by at most one.
        norm=f'uint32_t r={s.scale}u*z+{s.bias}u;'
        if s.scale==2 and s.bias<=1:
            norm+=' r=r>=q?r-q:r;'
        elif s.scale!=1 or s.bias!=0:
            norm+=' r-=uint32_t((uint64_t(r)*t[k].inv)>>32)*q; r=r>=q?r-q:r;'
        def loop(lo,hi,hit):
            if lo==hi:return ''
            return f'''
  for (uint32_t k={lo};k<{hi};++k) {{
    uint32_t q=t[k].q;
    uint32_t z=uint32_t(x-uint64_t((__uint128_t(x)*recip[k])>>64)*q);
    z=z>=q?z-q:z;
    {norm}
    mask |= {hit};
  }}'''
        return f'''// Generated from the scan specification.
#pragma once
#include <bit>
#include <stdint.h>
inline constexpr int scan_need={s.need};
inline constexpr uint32_t scan_moduli={len(self.rows)}u;
inline constexpr uint32_t scan_cells={max(1,len(self.lookup))}u;
using Cell={"uint8_t" if self.index else "uint32_t"};
struct Entry {{ uint32_t q,inv,w[8],offset,bias; }};
static_assert(sizeof(Entry)==48);
inline uint32_t eval_mask(uint64_t x,const Entry* t,const uint64_t* recip,const Cell* lut){{
  uint32_t mask=0;
  {loop(0,self.split,self.lookup_code())}
  {loop(self.split,len(self.rows),self.bit_code())}
  return mask & {s.mask}u;
}}
inline constexpr uint32_t scan_block_size=8192;
{vector}{regular}
template<class Emit>
void scan_block(uint32_t n,const uint64_t* xs,const uint32_t* valid,const Entry* t,
              const uint64_t* recip,const Cell* lut,Emit emit){{{regular_call}
  uint32_t i=0;{vector_call}
  for(;i<n;i++){{
    uint32_t h=eval_mask(xs[i],t,recip,lut);
    emit(i,h,std::popcount(h & valid[i])>={s.need});
  }}
}}
// An irregular block does not disable sieving elsewhere in the batch.
template<class Emit>
void cpu_scan(uint32_t n,const uint64_t* xs,const uint32_t* valid,const Entry* t,
              const uint64_t* recip,const Cell* lut,Emit emit){{
  for(uint32_t base=0;base<n;){{
    const auto len=n-base<scan_block_size?n-base:scan_block_size;
    scan_block(len,xs+base,valid+base,t,recip,lut,
               [&](uint32_t i,uint32_t h,bool pass){{ emit(base+i,h,pass); }});
    base+=len;
  }}
}}
'''

    def metal(self):
        s=self.spec
        indices=range(3 if self.pack_low else 0,8)
        seed='low' if self.pack_low else 't[k].bias'
        dot=seed+''.join(f' + b{j}*t[k].w[{j}]' for j in indices)
        parts=[f'uint b{j}=(v[{j//4}]>>{8*(j%4)}u)&255u;' for j in indices]
        if self.pack_low:
            parts.append(f'uint low={s.scale}u*(v[0]&16777215u)+{s.bias}u;')
        unpack='\n  '.join(parts)
        def loop(lo,hi,hit,one):
            if lo==hi:return ''
            hint='  #pragma unroll 8' if one and hi-lo>=32 else ''
            return f'''{hint}
  for(uint k={lo}u+lane;k<{hi}u;k+=stride){{
    uint q=t[k].q;
    uint a={dot};
    uint r=a-mulhi(a,t[k].inv)*q;
    r=r>=q?r-q:r;
    mask |= {hit};
  }}'''
        def helper(name,one):
            return f'''inline uint {name}(uint2 v,constant Entry *t,device const Cell *lut,uint lane,uint stride){{
  {unpack}
  uint mask=0;
{loop(0,self.split,self.lookup_code(),one)}
{loop(self.split,len(self.rows),self.bit_code(),one)}
  return mask & {s.mask}u;
}}
'''
        # Unrolling helped independent threads on the M1 Pro, but cost
        # throughput on the cooperative kernel. Keep its loop separate.
        helpers=helper('mask_of',False)
        single='mask_of'
        if max(self.split,len(self.rows)-self.split)>=32:
            single='mask_one'
            helpers+=helper(single,True)
        return f'''#include <metal_stdlib>
using namespace metal;
typedef {"uchar" if self.index else "uint"} Cell;
struct Entry {{ uint q,inv,w[8],offset,bias; }};
{helpers}#define ARGS device const uint2* xs [[buffer(0)]], constant Entry* t [[buffer(1)]], device const Cell* lut [[buffer(2)]], device uint* out [[buffer(3)]], device const uint* valid [[buffer(4)]], uint i [[thread_position_in_grid]]
inline uint pack_result(uint h,uint valid){{return h | (uint(popcount(h&valid)>={s.need}u)<<31);}}
kernel void generated(ARGS){{out[i]=pack_result({single}(xs[i],t,lut,0,1),valid[i]);}}
kernel void collective(ARGS,uint lane [[thread_index_in_simdgroup]],uint width [[threads_per_simdgroup]]){{
  uint j=i/width;
  uint h=simd_or(mask_of(xs[j],t,lut,lane,width));
  if(lane==0) out[j]=pack_result(h,valid[j]);
}}
'''

    def write(self,folder):
        from struct import pack
        folder=Path(folder)
        folder.mkdir(exist_ok=True,parents=True)
        clean=lambda source: '\n'.join(line.rstrip() for line in source.splitlines())+'\n'
        (folder/'scan.hpp').write_text(clean(self.cpu()))
        (folder/'scan.metal').write_text(clean(self.metal()))
        from loops.portable import kernel
        (folder/'scan_gpu.h').write_text(clean(kernel(self)))
        rows=b''.join(pack('<12I',*e) for e in self.rows)
        inv=b''.join(pack('<Q',(1<<64)//q) for q in self.qs)
        lut=self.lookup or [0]
        (folder/'table.bin').write_bytes(rows+inv+(bytes(lut) if self.index else pack(f'<{len(lut)}I',*lut)))
