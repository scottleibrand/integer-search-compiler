#include <fstream>
#include <cassert>
#include "variable.hpp"

int main(){
    using I=uint32_t; using U=uint64_t;
    std::ifstream f("queries",std::ios::binary);
    auto read=[&](auto& v){ f.read(reinterpret_cast<char*>(&v),sizeof v);assert(f); };
    for(int k=0;k<7;k++){
        U hi,base;I n;read(hi);read(base);read(n);
        isc_variable::Plan p(hi,base);
        std::vector<U> x(n);
        std::vector<I> valid(n),group(n),stop(n),expected(n);
        for(I i=0;i<n;i++){
            read(x[i]);read(valid[i]);read(group[i]);read(stop[i]);read(expected[i]);
        }
        I seen=0;
        auto check=[&](I i,I h,bool ok){
            assert(seen==i && expected[i]==(h|(I(ok)<<31)));
            ++seen;
        };
        p.scan(0,nullptr,nullptr,nullptr,nullptr,check);
        p.scan(n,x.data(),valid.data(),group.data(),stop.data(),check);
        assert(seen==n);
        bool bad=false;
        try{p.run(~I(0),0,1,x.data(),valid.data(),check);}
        catch(const std::out_of_range&){bad=true;}
        assert(bad);
    }
    assert(f.peek()==EOF);
}
