// Compiled factor scopes and elimination order. Numeric tables are bound at run time.
#include <array>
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
                if(f.kind)z.cost+=a[f.ref+idx];
                else if(!a[f.ref+idx]){z.ways=0;return;}
            }
        }
    }
    int run(const Cost* a,uint mode,bool merge,uint threads,uint budget,int64_t* answer){
        const Program& p=mode?scored::program:feasible::program;
        Wide distinct=1;
        for(uint i=0;i<dims;++i){
            layout[i]=partition(a,i,layout.data()+start[i],merge,mode);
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
            // Free old tables when their shape changes. Other steps have
            // disjoint outputs. All workers finish before a table is read.
            auto& dst=tables[i];
            if(dst.size()!=rows)std::vector<Cell>(rows).swap(dst);
            uint jobs=cells>=4096?std::min(threads,rows):1;
            workers.apply(jobs,[&](size_t part){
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
                    dst[r]=best;
                }
            });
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
API int run_search(Sparse* s,const Cost* a,uint mode,uint merge,uint metal,uint threads,uint budget,int64_t* out){
    if(metal)return 2;
    try{return s->run(a,mode,merge,threads,budget,out);}
    catch(const std::exception& e){std::fprintf(stderr,"%s\n",e.what());return 3;}
}
