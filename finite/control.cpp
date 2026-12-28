// Benchmark only. Existing hand-written and generated full-grid scores
// folded to the same minimum, multiplicity and earliest input rank.
#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include "native.hpp"
using namespace std;
using uint=uint32_t;
#include "kernels/baselines.hpp"
#include "legacy.hpp"

struct Record { uint best=0, copies=0, rank=0; };
static inline void take(Record& a, uint v, uint n, uint rank) {
    if(!n)return;
    if(!a.copies || v<a.best)a={v,n,rank};
    else if(v==a.best){a.copies+=n;a.rank=min(a.rank,rank);}
}
#define API extern "C" __attribute__((visibility("default")))
API int check(const uint* a){
    try{
        for(uint i=0;i<CASES;++i){
            uint v=safe_case(i,a,nullptr);
            if(v!=triangle(i,a,nullptr) || v!=fast_case(i,a,nullptr))return 1;
        }
    }catch(...){return 2;}
    return 0;
}
API void run_control(const uint* a,uint workers,uint legacy,uint* out){
    static Workers pool;
    Record parts[64];
    pool.apply(workers,[&](size_t j){
        Record part;
        for(uint i=j*CASES/workers;i<(j+1)*CASES/workers;++i){
            uint v=legacy?fast_case(i,a,nullptr):triangle(i,a,nullptr);
            take(part,v,1,i);
        }
        parts[j]=part;
    });
    Record r;
    for(uint j=0;j<workers;++j)take(r,parts[j].best,parts[j].copies,parts[j].rank);
    out[0]=r.best;out[1]=r.copies;out[2]=r.rank;
}

// All single-row constraints are known up front. Each original assignment
// contributes to its five row bins and to the unconstrained optimum.
API void run_pins(const uint* a,uint workers,uint* out){
    static Workers pool;
    Record parts[64][161];
    pool.apply(workers,[&](size_t j){
        auto& part=parts[j];
        for(uint i=j*CASES/workers;i<(j+1)*CASES/workers;++i){
            uint v[5],sum=0,id=i;
            for(int k=4;k>=0;--k){
                v[k]=a[5+k*32+id%a[k]];
                id/=a[k];
            }
            const uint* w=a+165;
            for(int k=0;k<4;++k)for(int l=k+1;l<5;++l,w+=1024)
                sum+=w[(v[l]<<5)+v[k]];
            take(part[160],sum,1,i);
            for(int k=0;k<5;++k)take(part[k*32+v[k]],sum,1,i);
        }
    });
    for(uint i=0;i<161;++i){
        Record r;
        for(uint j=0;j<workers;++j){
            const auto& p=parts[j][i];
            take(r,p.best,p.copies,p.rank);
        }
        out[3*i]=r.best;out[3*i+1]=r.copies;out[3*i+2]=r.rank;
    }
}
