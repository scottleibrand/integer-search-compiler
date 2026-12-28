// One full-grid CPU pass. The generated traversal writes one private bin
// per requested projection per surviving assignment. Reduce after the barrier.
#include <cstdint>
#include <cstdio>
#include "native.hpp"
using uint=uint32_t;
using Cost=int64_t;
using Count=uint64_t;
struct Result { Cost cost; Count ways,rank; };
#include "combine.hpp"
#include "scatter.hpp"

extern "C" __attribute__((visibility("default")))
int run_batch(const Cost* a,uint mode,uint threads,int64_t* out){
    try{
        Workers pool;
        const uint jobs=std::min(threads,prefix_count);
        std::vector<Result> tables(size_t(jobs)*bin_count);
        pool.apply(jobs,[&](size_t j){
            auto row=tables.data()+j*bin_count;
            for(uint i=uint(j*prefix_count/jobs);i<(j+1)*prefix_count/jobs;++i)
                scatter(i,a,mode,row);
        });
        for(uint k=0;k<bin_count;++k){
            Result r{};
            for(uint j=0;j<jobs;++j)
                r=combine(r,tables[size_t(j)*bin_count+k],mode);
            out[3*k]=r.cost;
            out[3*k+1]=int64_t(r.ways);
            out[3*k+2]=int64_t(r.rank);
        }
        return 0;
    }catch(const std::exception& ex){
        std::fprintf(stderr,"%s\n",ex.what());
        return 1;
    }
}
