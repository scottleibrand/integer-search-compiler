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
