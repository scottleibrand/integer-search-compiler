"""Shared integer kernel for OpenCL, CUDA, HIP and a C++ differential oracle."""


def kernel(plan):
    s = plan.spec
    dot = ' + '.join(f'((uint)(v >> {j*8}) & 255u)*t[k].w[{j}]' for j in range(8))
    def loop(begin, end, hit):
        if begin == end:
            return ''
        return f'''
    for(uint k={begin}u;k<{end}u;++k){{
        uint value=t[k].bias + {dot};
        uint r=value % t[k].q;
        mask |= {hit};
    }}'''

    return f'''// Generated for a single scan specification. Integer operations only.
#ifdef ISC_OPENCL
typedef {"uchar" if plan.index else "uint"} Cell;
typedef struct {{uint q, inv, w[8], offset, bias;}} Entry;
typedef ulong Word;
#define READ __global const
#define WRITE __global
#define COUNT popcount
#define DEVICE __kernel
#define INDEX get_global_id(0)
#else
// Include scan.hpp before this header on C++ targets.
typedef uint32_t uint;
typedef uint64_t Word;
#define READ const
#define WRITE
#ifdef ISC_DEVICE
#define DEVICE __global__
#define INDEX (blockIdx.x * blockDim.x + threadIdx.x)
#define COUNT __popc
#else
#define DEVICE
#define INDEX host_index
#define COUNT std::popcount
#endif
#endif
DEVICE void evaluate_batch(READ Word* xs,READ uint* valid,READ Entry* t,READ Cell* lut,
                           WRITE uint* out,uint n
#if !defined(ISC_OPENCL) && !defined(ISC_DEVICE)
                           ,uint host_index
#endif
                           ){{
    uint i=(uint)INDEX;
    if(i>=n)return;
    Word v=xs[i];
    uint mask=0;
    {loop(0,plan.split,plan.lookup_code())}
    {loop(plan.split,len(plan.qs),plan.bit_code())}
    mask &= {s.mask}u;
    out[i]=mask | ((uint)(COUNT(mask & valid[i]) >= {s.need}) << 31);
}}
#undef READ
#undef WRITE
#undef COUNT
#undef DEVICE
#undef INDEX
'''
