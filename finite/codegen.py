"""Generate dense objective loops for a fixed table layout, with runtime grouping."""
from math import prod
from dataclasses import dataclass


@dataclass(frozen=True)
class Shape:
    sizes: tuple
    scores: tuple
    gates: tuple

    @property
    def terms(self):
        return self.scores + self.gates

    def size(self, axes):
        return prod(self.sizes[i] for i in axes)

    @property
    def words(self):
        return sum(map(self.size, self.terms))

    def prefix(self, target):
        # Split by a prefix of the Cartesian product. Keep the inner loops
        # intact for reuse, including on a GPU thread.
        n = 1
        for i, size in enumerate(self.sizes):
            n *= size
            if n >= target:
                return i+1
        return len(self.sizes)

    def layout(self):
        offset = 0
        for i, axes in enumerate(self.terms):
            yield axes, offset, i < len(self.scores)
            offset += self.size(axes)

    def setup(self, cpu_cut, metal_cut):
        # A slice has one contiguous run of 'stride' entries for each
        # assignment of the coordinates preceding this axis in the term.
        slices = []
        for axes, offset, score in self.layout():
            for j, axis in enumerate(axes):
                stride = self.size(axes[j+1:])
                runs = self.size(axes[:j])
                slices.append(f'{{{axis},{offset},{stride},{runs},{int(score)}}}')
        dims = len(self.sizes)
        return f"""constexpr uint dims={dims}, cpu_cut={cpu_cut}, gpu_cut={metal_cut};
constexpr uint layout_words={dims + 2*sum(self.sizes)}, words={self.words};
constexpr std::array<uint,dims> sizes={{{','.join(map(str,self.sizes))}}};
constexpr std::array<Slice,{len(slices)}> slices={{{{{','.join(slices)}}}}};
"""

    def block(self, cut, metal, bins=None):
        # At each nesting depth, check newly available predicates, add each
        # newly known term once and propagate the original rank and weight.
        qualifier = 'device ' if metal else ''
        lines = [f'inline Result block(uint id, {qualifier}const Cost* a, {qualifier}const uint* d, uint mode) {{',
                 '    Result out = {0,0,0};']
        if bins is not None:
            # The shared pass uses original digits, even if the base score
            # cannot distinguish two values that a later query can separate.
            lines = ['inline void scatter(uint id, const Cost* a, uint mode, Result* out) {']
        def size(i):
            return f'd[{i}]' if bins is None else f'{self.sizes[i]}u'

        for i in reversed(range(cut)):
            lines.append(f'    const uint c{i} = id % {size(i)};')
            if i:
                lines.append(f'    id /= {size(i)};')
        level = 1

        def emit(s):
            lines.append('    '*level + s)

        offset = len(self.sizes)
        for i in range(len(self.sizes)+1):
            if i:
                j = i-1
                if j >= cut:
                    emit(f'for (uint c{j}=0; c{j}<{size(j)}; ++c{j}) {{')
                    level += 1
                if bins is None:
                    emit(f'const uint x{j}=d[{offset}+2*c{j}];')
                    emit(f'const Count w{i}=w{j}*d[{offset}+2*c{j}+1];')
                else:
                    emit(f'const uint x{j}=c{j};')
                emit(f'const Count r{i}=r{j}*{self.sizes[j]}u+x{j};')
                offset += 2*self.sizes[j]
            else:
                emit('const Count w0=1, r0=0;')
            terms, gates = [], []
            for axes, start, score in self.layout():
                if (axes[-1]+1 if axes else 0) != i:
                    continue
                addr = str(start)+'u'
                for k, axis in enumerate(axes):
                    addr += f'+{self.size(axes[k+1:])}u*x{axis}'
                (terms if score else gates).append(f'a[{addr}]')
            if gates:
                action = 'continue' if i > cut else ('return out' if bins is None else 'return')
                emit(f"if (!({' && '.join(gates)})) {action};")
            val = f's{i-1}' if i else '0'
            if terms:
                val += ' + (mode ? ('+' + '.join(terms)+') : 0)'
            emit(f'const Cost s{i}={val};')
        n = len(self.sizes)
        if bins is None:
            emit(f'Result z = {{s{n},w{n},r{n}}};')
            emit('out = combine(out,z,mode);')
        else:
            emit(f'Result z = {{s{n},1,r{n}}};')
            for k, (scope, start) in enumerate(bins.items()):
                addr = f'{start}u'
                for j, axis in enumerate(scope):
                    addr += f'+{self.size(scope[j+1:])}u*x{axis}'
                emit(f'Result& b{k}=out[{addr}];')
                emit(f'b{k}=combine(b{k},z,mode);')
        while level>1:
            level -= 1
            emit('}')
        if bins is None:
            emit('return out;')
        lines.append('}')
        return '\n'.join(lines)+'\n'

    def emit(self):
        cpu, gpu = self.prefix(64), self.prefix(4096)
        header = self.setup(cpu, gpu) + self.block(cpu, False)
        metal = METAL_TYPES + COMBINE + self.block(gpu, True) + METAL_BODY
        return header, metal


COMBINE = '''
inline Result combine(Result x, Result y, uint mode) {
    if (!x.ways) return y;
    if (!y.ways) return x;
    if (x.cost == y.cost) {
        x.ways += y.ways;
        if (y.rank < x.rank) x.rank = y.rank;
        return x;
    }
    return (mode==2 ? y.cost>x.cost : y.cost<x.cost) ? y : x;
}
'''

METAL_TYPES = '''#include <metal_stdlib>
using namespace metal;
typedef int Cost;
typedef uint Count;
struct Result { Cost cost; Count ways,rank; };
'''

METAL_BODY = '''
kernel void search(device const Cost* a [[buffer(0)]], device const uint* d [[buffer(1)]],
                   device Result* out [[buffer(2)]], constant uint& mode [[buffer(3)]],
                   constant uint& count [[buffer(4)]], uint id [[thread_position_in_grid]],
                   uint lane [[thread_index_in_threadgroup]], uint group [[threadgroup_position_in_grid]]) {
    threadgroup Result work[128];
    Result z = {0,0,0};
    if (id<count) z=block(id,a,d,mode);
    work[lane]=z;
    for(uint gap=64; gap; gap/=2){
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if(lane<gap) work[lane]=combine(work[lane],work[lane+gap],mode);
    }
    if(!lane) out[group]=work[0];
}
'''
