// Join the emitted filter to the original host search. Modes 3..5 cover both
// direct and long-row candidates. Modes 6..8 replace only the direct loop.
#include <fstream>
#include "scan.hpp"
static constexpr I N=scan_moduli;
struct Specialization {
    Entry rows[N]; U inv[N]; vector<Cell> lut;
#ifdef ISC_METAL
    id<MTLComputePipelineState> ps[2];
    id<MTLBuffer> entries,lookup;
#endif
    Specialization(Device& d,const Sieve& s){
        assert(s.nx==N);
        ifstream file("table.bin",ios::binary|ios::ate);
        size_t size=size_t(file.tellg());assert(file && size>sizeof(rows)+sizeof(inv));
        lut.resize((size-sizeof(rows)-sizeof(inv))/sizeof(Cell));
        file.seekg(0);file.read((char*)rows,sizeof(rows));file.read((char*)inv,sizeof(inv));
        file.read((char*)lut.data(),lut.size()*sizeof(Cell));assert(file);
        for(I i=0;i<N;i++)assert(rows[i].q==s.all.ps[i].s);
#ifdef ISC_METAL
        if(!d.ready)return;
        d.ready=false;
        entries=[d.dev newBufferWithBytes:rows length:sizeof(rows) options:MTLResourceStorageModeShared];
        lookup=[d.dev newBufferWithBytes:lut.data() length:lut.size()*sizeof(Cell) options:MTLResourceStorageModeShared];
        if(!entries || !lookup)return;
        NSError* err=nil;
        auto text=[NSString stringWithContentsOfFile:@"scan.metal" encoding:NSUTF8StringEncoding error:&err];
        auto lib=[d.dev newLibraryWithSource:text options:nil error:&err];
        if(!lib){NSLog(@"%@",err);return;}
        for(int j=0;j<2;j++){
            auto fun=[lib newFunctionWithName:j?@"collective":@"generated"];
            ps[j]=[d.dev newComputePipelineStateWithFunction:fun error:&err];
            if(!ps[j]){NSLog(@"%@",err);return;}
        }
        d.ready=ps[0].maxTotalThreadsPerThreadgroup>=128 && ps[1].maxTotalThreadsPerThreadgroup>=128;
#endif
    }
};
static Specialization* compiled;
struct CompiledBatch {
    static constexpr I cap=65536;
    Search<A>& s; Device& d; int kind; bool audit; I n=0;
#ifdef ISC_METAL
    id<MTLBuffer> input,output,allowed;
#endif
    U* xs; I *valid,*packed;
    vector<U> local; vector<I> flags;
    CompiledBatch(Search<A>& a,Device& gpu,int m,bool check):s(a),d(gpu),kind(m%3),audit(check){
        if(!kind){local.resize(cap);flags.resize(cap);xs=local.data();valid=flags.data();return;}
#ifdef ISC_METAL
        input=[d.dev newBufferWithLength:8*cap options:MTLResourceStorageModeShared];
        output=[d.dev newBufferWithLength:4*cap options:MTLResourceStorageModeShared];
        allowed=[d.dev newBufferWithLength:4*cap options:MTLResourceStorageModeShared];
        assert(input && output && allowed);
        xs=(U*)input.contents;valid=(I*)allowed.contents;packed=(I*)output.contents;
#else
        std::abort();
#endif
    }
    inline void emit(I i,I bits,bool pass){
        // The 14-bit direct mask always lacks its two assigned bits. A long
        // survivor asks about all 16. Count both stages as upstream does.
        if(audit){
            I ref=s.s.all.hits(xs[i],s.s.nx);
            assert(bits==ref && pass==(popcount(ref&valid[i])>=6));
        }
        if(valid[i]==mask || pass)++s.o.passed;
        if(!pass)return;
        ++s.o.full;
        I finalMask=s.s.full(xs[i]);
        if(popcount(finalMask)>=K-1)s.o.out.emplace_back(xs[i],finalMask);
    }
    void flush(){
        if(!n)return;
        if(kind==0){
            cpu_scan(n,xs,valid,compiled->rows,compiled->inv,compiled->lut.data(),
                     [&](I i,I h,bool p){emit(i,h,p);});
        }
#ifdef ISC_METAL
        else @autoreleasepool{
            auto pipe=compiled->ps[kind-1];
            auto cmd=[d.queue commandBuffer];auto enc=[cmd computeCommandEncoder];
            [enc setComputePipelineState:pipe];
            [enc setBuffer:input offset:0 atIndex:0];[enc setBuffer:compiled->entries offset:0 atIndex:1];
            [enc setBuffer:compiled->lookup offset:0 atIndex:2];[enc setBuffer:output offset:0 atIndex:3];
            [enc setBuffer:allowed offset:0 atIndex:4];
            NSUInteger width=(kind==1?1:pipe.threadExecutionWidth);
            [enc dispatchThreads:MTLSizeMake(n*width,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
            [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
            if(cmd.status!=MTLCommandBufferStatusCompleted){NSLog(@"%@",cmd.error);exit(9);}
            for(I i=0;i<n;i++)emit(i,packed[i]&0x7fffffff,packed[i]>>31);
        }
#endif
        n=0;
    }
};
static void generated_collect(void* p,U x,I valid){
    auto& b=*static_cast<CompiledBatch*>(p);
    b.xs[b.n]=x;b.valid[b.n++]=valid;
    if(b.n==b.cap)b.flush();
}
