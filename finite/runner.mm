// Host for one generated finite search shape. Inputs are immutable during a call.
#include <array>
#include <cstdint>
#include <cstdio>
#include <limits>
#include <numeric>
#include <stdexcept>
#include "native.hpp"
using uint=uint32_t;
using Cost=int64_t;
using Count=uint64_t;
struct Result { Cost cost; Count ways,rank; };
struct Slice { uint axis, offset, stride, runs, score; };
#include "combine.hpp"
#include "objective.hpp"

struct Session {
    Workers workers;
    std::vector<uint> layout;
    std::vector<Result> parts;
#ifdef ISC_METAL
    id<MTLDevice> device=nil;
    id<MTLComputePipelineState> pipe=nil;
    id<MTLCommandQueue> queue=nil;
    id<MTLBuffer> data=nil, digits=nil, results=nil;
    struct Small { int32_t cost; uint ways,rank; };
    static_assert(sizeof(Small)==12);
    void start(const char* source) {
        device=metal_device();
        if(!device)return;
        NSError* err=nil;
        auto lib=[device newLibraryWithSource:[NSString stringWithUTF8String:source] options:nil error:&err];
        auto fn=[lib newFunctionWithName:@"search"];
        auto compiled=fn?[device newComputePipelineStateWithFunction:fn error:&err]:nil;
        if(!compiled || compiled.maxTotalThreadsPerThreadgroup<128){
            if(err)NSLog(@"%@",err);
            return;
        }
        queue=[device newCommandQueue];
        data=[device newBufferWithLength:std::max(1u,words)*sizeof(int32_t) options:MTLResourceStorageModeShared];
        digits=[device newBufferWithLength:std::max(1u,layout_words)*sizeof(uint) options:MTLResourceStorageModeShared];
        if(queue && data && digits)pipe=compiled;
    }
    Result gpu(const Cost* a, uint n, uint mode) {
        if(!pipe)throw std::runtime_error("Metal unavailable");
        uint groups=(n+127)/128;
        size_t bytes=size_t(groups)*sizeof(Small);
        if(!results || results.length<bytes)
            results=[device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
        if(!results)throw std::runtime_error("Metal allocation");
        std::copy_n(a,words,(int32_t*)data.contents);
        std::copy(layout.begin(),layout.end(),(uint*)digits.contents);
        auto cmd=[queue commandBuffer];
        auto enc=[cmd computeCommandEncoder];
        if(!enc)throw std::runtime_error("Metal encoder");
        [enc setComputePipelineState:pipe];
        [enc setBuffer:data offset:0 atIndex:0];
        [enc setBuffer:digits offset:0 atIndex:1];
        [enc setBuffer:results offset:0 atIndex:2];
        [enc setBytes:&mode length:4 atIndex:3];
        [enc setBytes:&n length:4 atIndex:4];
        [enc dispatchThreadgroups:MTLSizeMake(groups,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
        [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
        if(cmd.status!=MTLCommandBufferStatusCompleted)throw std::runtime_error("Metal dispatch");
        Result r{};
        auto p=(Small*)results.contents;
        for(uint i=0;i<groups;++i)r=combine(r,{p[i].cost,p[i].ways,p[i].rank},mode);
        return r;
    }
#endif

    // Equal classes have equal complete slices in every relevant term.
    // Sorting compares actual values, and the smallest original index breaks ties.
    uint partition(const Cost* a, uint axis, uint* out, bool merge, uint mode) {
        const uint n=sizes[axis];
        if(!merge || n==1){
            for(uint i=0;i<n;++i){out[2*i]=i;out[2*i+1]=1;}
            return n;
        }
        auto compare=[&](uint x,uint y){
            for(const auto& f:slices){
                if(f.axis!=axis || (!mode && f.score))continue;
                for(uint p=0;p<f.runs;++p){
                    const Cost* base=a+f.offset+p*n*f.stride;
                    const Cost* u=base+x*f.stride;
                    const Cost* v=base+y*f.stride;
                    for(uint k=0;k<f.stride;++k)
                        if(u[k]!=v[k])return u[k]<v[k]?-1:1;
                }
            }
            return 0;
        };
        std::vector<uint> keys(n);
        std::iota(keys.begin(),keys.end(),0u);
        std::sort(keys.begin(),keys.end(),[&](uint x,uint y){
            int c=compare(x,y);
            return c?c<0:x<y;
        });
        uint count=0;
        for(uint x:keys){
            if(count && !compare(x,out[2*count-2]))++out[2*count-1];
            else{out[2*count]=x;out[2*count+1]=1;++count;}
        }
        if(count==n)
            for(uint i=0;i<n;++i)out[2*i]=i;
        return count;
    }
    int solve(const Cost* a,uint mode,bool merge,bool metal,uint threads,uint budget,int64_t* answer){
        layout.resize(layout_words);
        uint prefix=1,offset=dims;
        Count total=1;
        for(uint i=0;i<dims;++i){
            uint n=partition(a,i,layout.data()+offset,merge,mode);
            layout[i]=n;
            offset+=2*sizes[i];
            total*=n;
            if(total>budget)return 1;
            if(i<(metal?gpu_cut:cpu_cut))prefix*=n;
        }
        Result result{};
        if(metal){
#ifdef ISC_METAL
            result=gpu(a,prefix,mode);
#else
            return 2;
#endif
        }else{
            uint jobs=std::min(threads,prefix);
            parts.resize(jobs);
            workers.apply(jobs,[&](size_t j){
                Result r{};
                for(uint i=uint(j*prefix/jobs);i<(j+1)*prefix/jobs;++i)
                    r=combine(r,block(i,a,layout.data(),mode),mode);
                parts[j]=r;
            });
            for(auto p:parts)result=combine(result,p,mode);
        }
        answer[0]=result.cost;answer[1]=int64_t(result.ways);
        answer[2]=int64_t(result.rank);answer[3]=int64_t(total);
        return 0;
    }
};

#define API extern "C" __attribute__((visibility("default")))
API Session* create_session(const char* src, int* gpu) {
    ISC_POOL {
        *gpu=0;
        auto s=new Session;
#ifdef ISC_METAL
        s->start(src);
        *gpu=s->pipe!=nil;
#endif
        return s;
    }
}
API void destroy_session(Session* s){ISC_POOL {delete s;}}
API int run_search(Session* s,const Cost* a,uint mode,uint merge,uint metal,uint threads,uint budget,int64_t* out) {
    ISC_POOL {
        try{return s->solve(a,mode,merge,metal,threads,budget,out);}
        catch(const std::exception& e){std::fprintf(stderr,"%s\n",e.what());return 3;}
    }
}
