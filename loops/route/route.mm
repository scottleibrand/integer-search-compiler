#include "native.hpp"
#include <memory>
#include <cstdint>
#define UNIT_LOW
static void collect(void*,uint64_t,uint32_t);
#include "low.hpp"
#include <random>
static double now(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
#ifdef ISC_METAL
struct Params {I q,inv,w[8],offset;};
static const char *code=R"MSL(
#include <metal_stdlib>
using namespace metal;
struct Params{uint q,inv,w[8],offset;};
inline uint hits(uint2 v,constant Params *t,device const uchar *lut,uint count,uint lane,uint stride){
    uint hit=0;
    for(uint k=lane;k<count;k+=stride){
      uint q=t[k].q;
      uint a=1;
      #pragma unroll
      for(uint j=0;j<8;j++)a+=((v[j/4]>>(8*(j%4)))&255u)*t[k].w[j];
      uint r=a-mulhi(a,t[k].inv)*q;
      r=r>=q?r-q:r;
      if(q<65536) hit |= 1u<<lut[t[k].offset+r];
      else if((r&(r-1))==0 && r<=65536u) hit|=r>>1;
    }
    return hit&65535u;
}
#define ARGS device const uint2 *x [[buffer(0)]],constant Params *t [[buffer(1)]],device const uchar *lut [[buffer(2)]], device uint *out [[buffer(3)]],constant uint &N [[buffer(4)]],uint i [[thread_position_in_grid]]
kernel void across(ARGS){out[i]=hits(x[i],t,lut,N,0,1);}
kernel void within(ARGS,uint lane [[thread_index_in_simdgroup]],uint width [[threads_per_simdgroup]]){
    uint j=i/width;
    uint h=simd_or(hits(x[j],t,lut,N,lane,width));
    if(!lane) out[j]=h;
}
)MSL";
struct Device {
    id<MTLDevice> dev=metal_device();
    id<MTLCommandQueue> queue;
    id<MTLComputePipelineState> ps[2];
    id<MTLBuffer> table,lut;
    bool ready=false;
    I count;
    Device(const Sieve& s):count(s.nx){
        if(!dev)return;
        NSError* err=nil;
        auto lib=[dev newLibraryWithSource:[NSString stringWithUTF8String:code] options:nil error:&err];
        if(!lib){NSLog(@"%@",err);return;}
        queue=[dev newCommandQueue];
        for(int i=0;i<2;i++){
            ps[i]=[dev newComputePipelineStateWithFunction:[lib newFunctionWithName:i?@"within":@"across"] error:&err];
            if(!ps[i]){NSLog(@"%@",err);return;}
        }
        if(!queue || ps[0].maxTotalThreadsPerThreadgroup<128 || ps[1].maxTotalThreadsPerThreadgroup<128)return;
        vector<Params> ts;
        for(I i=0;i<count;i++){
            auto& m=s.all.ps[i]; assert(m.s<=1600u*1600u);
            Params t={I(m.s),I(UINT32_MAX/m.s),{},m.offset}; U a=1;
            for(int j=0;j<8;j++){t.w[j]=(U(2)<<(8*j))%m.s;a+=255*t.w[j];}
            assert(a<=UINT32_MAX);ts.push_back(t);
        }
        table=[dev newBufferWithBytes:ts.data() length:ts.size()*sizeof(Params) options:MTLResourceStorageModeShared];
        lut=[dev newBufferWithBytes:s.all.lookup.data() length:s.all.lookup.size() options:MTLResourceStorageModeShared];
        ready=table && lut;
    }
    const char* name() const {return ready?dev.name.UTF8String:"CPU";}
};
struct BatchSearch {
    Search<A>& search; Device& d; int mode; bool audit;
    I len=0,cap; id<MTLBuffer> input,output;
    vector<I> valid; U *xs; I *hits;
    BatchSearch(Search<A>& a,Device& gpu,int m,bool check,I size):search(a),d(gpu),mode(m),audit(check),cap(size),valid(cap){
        input=[d.dev newBufferWithLength:8*cap options:MTLResourceStorageModeShared];
        output=[d.dev newBufferWithLength:4*cap options:MTLResourceStorageModeShared];
        assert(input && output);
        xs=(U*)input.contents; hits=(I*)output.contents;
    }
    void flush(){if(!len)return;@autoreleasepool{
        auto pipeline=d.ps[mode-1];
        auto cmd=[d.queue commandBuffer];auto enc=[cmd computeCommandEncoder];
        [enc setComputePipelineState:pipeline];
        [enc setBuffer:input offset:0 atIndex:0];[enc setBuffer:d.table offset:0 atIndex:1];
        [enc setBuffer:d.lut offset:0 atIndex:2];[enc setBuffer:output offset:0 atIndex:3];
        [enc setBytes:&d.count length:4 atIndex:4];
        NSUInteger threads=mode==1?len:len*pipeline.threadExecutionWidth;
        [enc dispatchThreads:MTLSizeMake(threads,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
        [enc endEncoding];[cmd commit];[cmd waitUntilCompleted];
        if(cmd.status!=MTLCommandBufferStatusCompleted){NSLog(@"%@",cmd.error);exit(6);}
        for(I i=0;i<len;i++){
            if(audit)assert(hits[i]==search.s.all.hits(xs[i],d.count));
            if(popcount(hits[i]&valid[i])>=6)search.candidate(xs[i]);
        }
        len=0;
    }}
};
static void collect(void* p,U x,I v){
    auto& b=*static_cast<BatchSearch*>(p);
    b.xs[b.len]=x;b.valid[b.len++]=v;
    if(b.len==b.cap)b.flush();
}
#else
struct Device {
    bool ready=false;
    explicit Device(const Sieve&){}
    const char* name() const {return "CPU";}
};
static void collect(void*,U,I){std::abort();}
#endif
#include "bridge.mm"
struct Result { Totals t; double ms; };
static Result runSearch(Tune& t,Sieve& s,Device& gpu,int mode,int workers,I left,I right,bool audit){
    double start=now();
    vector<array<I,2>> jobs;
    if(!left){
        // Same hash partition as Search<A>::enumerate, job zero.
        for(I i=0;i<s.n;i++)for(I j=s.nx;j<i;j++){
            U z=65537*U(i+1)+(j+1);
            z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;
            z^=z>>27;z*=0x94d049bb133111ebULL;z^=z>>31;
            if(z%right==0)jobs.push_back({i,j});
        }
    }else for(I j=s.nx;j<s.n;j++)if(left*U(left)<=s.all.ps[j].s && s.all.ps[j].s<U(right)*right)
      for(I i=j+1;i<s.n && s.all.ps[i].s<U(right)*right;i++)jobs.push_back({i,j});
    assert(!jobs.empty());
    vector<Totals> totals(workers);auto ptr=totals.data();
    const auto* js=&jobs;auto* tp=&t;auto* sp=&s;auto* gp=&gpu;
    static Workers pool;
    pool.apply(workers,[=](size_t w){
        ISC_POOL {
            Search<A> a(*tp,*sp);
#ifdef ISC_METAL
            unique_ptr<BatchSearch> batch;
#endif
            unique_ptr<CompiledBatch> cb;
            if(mode>=3){
                cb=make_unique<CompiledBatch>(a,*gp,mode,audit);a.generated=cb.get();
                a.includeLong=mode<6;
            }
#ifdef ISC_METAL
            else if(mode){batch=make_unique<BatchSearch>(a,*gp,mode,audit,65536);a.batch=batch.get();}
#endif
            for(size_t j=w;j<js->size();j+=workers){a.idx=(*js)[j];a.tuple();}
            if(cb)cb->flush();
#ifdef ISC_METAL
            else if(batch)batch->flush();
#endif
            ptr[w]=std::move(a.o);
        }
    });
    Totals sum;
    for(auto& a:totals){
        sum.tuples+=a.tuples;sum.assign+=a.assign;sum.nonempty+=a.nonempty;sum.visited+=a.visited;
        sum.first+=a.first;sum.direct+=a.direct;sum.roots+=a.roots;
        sum.passed+=a.passed;sum.full+=a.full;
        sum.out.insert(sum.out.end(),a.out.begin(),a.out.end());
    }
    sort(sum.out.begin(),sum.out.end());
    return {sum,(now()-start)*1000};
}
static bool same(const Totals& a,const Totals& b){
    return a.tuples==b.tuples && a.assign==b.assign && a.nonempty==b.nonempty &&
      a.visited==b.visited && a.first==b.first && a.direct==b.direct && a.roots==b.roots &&
      a.passed==b.passed && a.full==b.full && a.out==b.out;
}
int main(int argc,char**argv){ISC_POOL{
    assert(argc==8);
    const char *p[]={"","A","9223372036854775808","9223372036854775808","200000","1600","127","37","12","1","0"};
    bool control=atoi(argv[3])==47&&atoi(argv[4])==888;
    string base=to_string(2196376850869726373ULL/2),span=to_string(3ULL*887*887*47*47);
    if(control){p[2]=base.c_str();p[3]=span.c_str();p[4]="887";p[5]="41";p[6]="31";p[7]="19";}
    p[8]=argv[5];
    double t0=now();Tune t(const_cast<char**>(p));Sieve s(t);
    double t1=now();Device gpu(s);double t2=now();
    Specialization spec(gpu,s);compiled=&spec;double t3=now();
    cout<<"generated setup ms "<<(t3-t2)*1000<<endl;
    int rounds=atoi(argv[1]),workers=atoi(argv[2]);I l=atoi(argv[3]),r=atoi(argv[4]);
    assert(rounds>0&&workers>0&&workers<=16&&((t.x<l&&l<r&&r<=200001)||(!l&&r>=512)));
    cout<<gpu.name()<<" workers "<<workers<<" cut "<<t.cut<<(l?" prime window ":" hash ")<<l<<" "<<r<<" setup ms "<<(t1-t0)*1e3<<" metal init ms "<<(t2-t1)*1e3<<endl;

    string modes=argv[6],audits=argv[7];
    assert(!modes.empty() && modes.front()=='0');
    if(!gpu.ready){
        auto unsupported=[](char c){return (c-'0')%3!=0;};
        std::erase_if(modes,unsupported);
        std::erase_if(audits,unsupported);
        cout<<"Metal unavailable, CPU modes "<<modes<<" audits "<<audits<<endl;
    }
    Totals ref;
    for(int b=0;b<rounds;b++)for(size_t z=0;z<modes.size();z++){
        int m=modes[(z+b)%modes.size()]-'0';assert(m>=0&&m<=8);
        auto res=runSearch(t,s,gpu,m,workers,l,r,false);
        if(b==0&&z==0){ref=res.t;cout<<"counts";ref.print();cout<<endl;}
        assert(same(ref,res.t));
        cout<<"time "<<b<<" "<<m<<" "<<res.ms<<endl;
    }
    for(char code:audits){
        int m=code-'0';assert(m>=1&&m<=8);
        assert(same(ref,runSearch(t,s,gpu,m,workers,l,r,true).t));
        cout<<"mask audit "<<m<<" passed"<<endl;
    }
    if(!l&&r==512){
        // Direct comparison with the independently archived first A shard.
        assert(ref.tuples==306627 && ref.assign==73590480 && ref.nonempty==31791644);
        assert(ref.visited==11724521019ULL && ref.first==6404244408299935474ULL);
        if(t.cut==12)assert(ref.direct==63905349 && ref.roots==2111156918ULL &&
                             ref.passed==5621230 && ref.full==514279);
        assert(ref.out.empty());
        cout<<"production reference matches"<<endl;
    }
    if(control){
        assert(find(ref.out.begin(),ref.out.end(),pair<U,I>{2196376850869726373ULL/2,32767})!=ref.out.end());
        cout<<"known witness recovered"<<endl;
    }
    cout<<"all counters, outputs and audited masks match"<<endl;
}}
