// Compiled factor scopes and elimination order. Numeric tables are bound at run time.
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <numeric>
#include "native.hpp"
using uint=uint32_t;
using Cost=int64_t;
struct Slice { uint axis, offset, stride, runs, score; };
struct Input { uint kind, ref, first, width; };
struct Step { uint axis, first, width, begin, inputs; };
struct Program { const uint* axes; const Input* input; const Step* step; };
#include "objective.hpp"
#include "partition.hpp"

// Counts and original mixed-radix ranks are bounded by the full domain
// product. Combining messages only joins disjoint eliminated coordinates.
struct Wide {
    std::array<uint64_t,limbs> a{};
    Wide(uint64_t n=0){a[0]=n;}
    bool operator==(const Wide&) const = default;
    bool zero() const{
        for(auto x:a)if(x)return false;
        return true;
    }
    bool operator<(const Wide& b) const{
        for(uint i=limbs;i-->0;)if(a[i]!=b.a[i])return a[i]<b.a[i];
        return false;
    }
    void add(const Wide& b){
        __uint128_t carry=0;
        for(uint i=0;i<limbs;++i){
            carry+=__uint128_t(a[i])+b.a[i];
            a[i]=uint64_t(carry);
            carry>>=64;
        }
    }
    Wide operator*(const Wide& b) const{
        Wide z;
        for(uint i=0;i<limbs;++i){
            if(!a[i])continue;
            __uint128_t carry=0;
            for(uint j=0;j<limbs-i;++j){
                carry+=__uint128_t(a[i])*b.a[j]+z.a[i+j];
                z.a[i+j]=uint64_t(carry);
                carry>>=64;
            }
        }
        return z;
    }
};

struct Cell {
    Cost cost=0;
    Wide ways=0,rank=0;
    bool operator==(const Cell&) const = default;
    void take(const Cell& x,uint mode){
        if(x.ways.zero())return;
        if(ways.zero() || (mode==2?x.cost>cost:x.cost<cost))*this=x;
        else if(x.cost==cost){
            ways.add(x.ways);
            if(x.rank<rank)rank=x.rank;
        }
    }
};
using Digits=std::array<uint,dims>;

struct Sparse {
    Workers workers;
    std::array<std::vector<Cell>,dims> tables;
    std::array<Wide,dims> place;
    Digits start{};
    std::vector<uint> layout;
    Wide product;
    std::vector<Cost> previous;
    std::vector<uint> old_class;
    bool valid=false, last_merge=false;
    uint last_mode=0;
    Sparse():layout(layout_words){
        uint offset=dims;
        for(uint i=0;i<dims;++i){
            start[i]=offset;
            offset+=sizes[i]*2;
        }
        product=1;
        for(uint i=dims;i-->0;){
            place[i]=product;
            product=product*Wide(sizes[i]);
        }
    }
    // Local factors use original digits. Intermediate messages use class digits.
    void join(const Program& p,const Step& step,const Cost* a,Cell& z,
              const Digits& cls,const Digits& orig) const{
        for(uint j=0;j<step.inputs;++j){
            const Input& f=p.input[step.begin+j];
            uint idx=0;
            if(f.kind==2){
                for(uint k=0;k<f.width;++k){
                    uint i=p.axes[f.first+k];
                    idx=idx*layout[i]+cls[i];
                }
                const auto& x=tables[f.ref][idx];
                if(x.ways.zero()){z.ways=0;return;}
                z.cost+=x.cost;
                z.ways=z.ways*x.ways;
                z.rank.add(x.rank);
            }else{
                for(uint k=0;k<f.width;++k){
                    uint i=p.axes[f.first+k];
                    idx=idx*sizes[i]+orig[i];
                }
                if(f.kind)z.cost+=a[offsets[f.ref]+idx];
                else if(!a[offsets[f.ref]+idx]){z.ways=0;return;}
            }
        }
    }
    int run(const Cost* a,uint mode,bool merge,uint threads,uint budget,bool incremental,int64_t* answer){
        const Program& p=mode?scored::program:feasible::program;
        const bool warm=incremental && valid && mode==last_mode && merge==last_merge;
        // Any exception, budget error or interrupted update must leave a cold cache.
        valid=false;
        std::array<bool,dims> inspect{},changed_class{},dirty{},changed{};
        uint recomputed=0,rebuilt=0,checked=0,propagated=0;
        if(warm){
            // Each direct input has exactly one consumer. Scalar terms are
            // consumed by the unconditional final join and need no marking.
            for(uint t=0;t<dims;++t){
                const Step& step=p.step[t];
                for(uint j=0;j<step.inputs;++j){
                    const Input& f=p.input[step.begin+j];
                    if(f.kind==2)continue;
                    uint begin=offsets[f.ref],end=offsets[f.ref+1];
                    if(std::memcmp(a+begin,previous.data()+begin,(end-begin)*sizeof(Cost))==0)continue;
                    dirty[step.axis]=true;
                    for(uint k=0;k<f.width;++k)inspect[p.axes[f.first+k]]=true;
                    std::copy(a+begin,a+end,previous.data()+begin);
                }
            }
        }else if(incremental){
            previous.assign(a,a+words);
        }
        Wide distinct=1;
        for(uint i=0;i<dims;++i){
            if(!warm || (merge && inspect[i])){
                uint* mapping=layout.data()+start[i];
                if(warm)old_class.assign(mapping,mapping+2*layout[i]);
                const uint n=partition(a,i,mapping,merge,mode);
                ++checked;
                // Every consumer of this axis reads class positions, the
                // original representatives and/or their multiplicities.
                changed_class[i]=!warm || n!=layout[i] ||
                                 !std::equal(old_class.begin(),old_class.end(),mapping);
                layout[i]=n;
            }
            distinct=distinct*Wide(layout[i]);
        }
        uint joined=0,peak=0;
        size_t stored=0;
        for(uint t=0;t<dims;++t){
            const Step& step=p.step[t];
            const uint i=step.axis;
            uint64_t cells=layout[i];
            if(cells>budget-joined)return 1;
            for(uint j=0;j<step.width;++j){
                cells*=layout[p.axes[step.first+j]];
                if(cells>budget-joined)return 1;
            }
            peak=std::max(peak,uint(cells));
            joined+=uint(cells);
            const uint rows=uint(cells)/layout[i];
            stored+=rows;
            if(stored>(256u<<20)/sizeof(Cell))return 4;
            bool update=!warm || dirty[i] || changed_class[i];
            for(uint k=0;k<step.width && !update;++k)
                update=changed_class[p.axes[step.first+k]];
            for(uint k=0;k<step.inputs && !update;++k){
                const Input& f=p.input[step.begin+k];
                if(f.kind==2)update=changed[f.ref];
            }
            if(!update)continue;
            recomputed+=uint(cells);
            ++rebuilt;
            // Free old tables when their shape changes. Other steps have
            // disjoint outputs. All workers finish before a table is read.
            auto& dst=tables[i];
            const bool compare=warm && dst.size()==rows;
            std::atomic<bool> different{!compare};
            if(dst.size()!=rows)std::vector<Cell>(rows).swap(dst);
            uint jobs=cells>=4096?std::min(threads,rows):1;
            workers.apply(jobs,[&](size_t part){
                bool diff=!compare;
                Digits cls{},orig{};
                for(uint r=uint(part*rows/jobs);r<(part+1)*rows/jobs;++r){
                    uint q=r;
                    for(uint k=step.width;k-->0;){
                        uint axis=p.axes[step.first+k];
                        cls[axis]=q%layout[axis];
                        q/=layout[axis];
                        orig[axis]=layout[start[axis]+2*cls[axis]];
                    }
                    Cell best;
                    for(uint d=0;d<layout[i];++d){
                        cls[i]=d;
                        orig[i]=layout[start[i]+2*d];
                        Cell z{0,Wide(layout[start[i]+2*d+1]),place[i]*Wide(orig[i])};
                        join(p,step,a,z,cls,orig);
                        best.take(z,mode);
                    }
                    if(!diff && !(best==dst[r]))diff=true;
                    dst[r]=best;
                }
                if(diff)different.store(true,std::memory_order_relaxed);
            });
            // Stop propagation only when cost, multiplicity AND first rank
            // agree across the whole message in its current indexing.
            changed[i]=different.load(std::memory_order_relaxed);
            propagated+=changed[i];
        }
        Cell final{0,1,0};
        join(p,p.step[dims],a,final,Digits{},Digits{});
        answer[0]=final.cost;
        answer[1]=joined;
        answer[2]=peak;
        size_t pos=3;
        for(const auto* v:{&final.ways,&final.rank,&distinct}){
            std::memcpy(answer+pos,v->a.data(),limbs*sizeof(uint64_t));
            pos+=limbs;
        }
        answer[pos++]=recomputed;
        answer[pos++]=rebuilt;
        answer[pos++]=checked;
        answer[pos++]=propagated;
        answer[pos++]=warm;
        last_merge=merge;
        last_mode=mode;
        valid=incremental;
        return 0;
    }
};

#define API extern "C" __attribute__((visibility("default")))
API Sparse* create_session(const char*, int* gpu) {
    *gpu=0;
    try{return new Sparse;}
    catch(...){return nullptr;}
}
API void destroy_session(Sparse* s){delete s;}
API int run_search(Sparse* s,const Cost* a,uint mode,uint merge,uint metal,uint threads,uint budget,uint incremental,int64_t* out){
    if(metal)return 2;
    try{return s->run(a,mode,merge,threads,budget,incremental,out);}
    catch(const std::exception& e){std::fprintf(stderr,"%s\n",e.what());return 3;}
}
