// A callback for every mask, even on rejected candidates. No CRT generation
// or finalist work in this comparison. The integrated search is in bench.py.
#include <fstream>
#include <random>
#define UNIT_LOW
#include "route/low65.cpp"
#include "scan.hpp"
#ifdef NDEBUG
#error Assertions are required
#endif

int main(){
    ifstream f("table.bin",ios::binary);
    Entry rows[scan_moduli];
    uint64_t recip[scan_moduli];
    vector<Cell> lut(scan_cells);
    f.read((char*)rows,sizeof rows);
    f.read((char*)recip,sizeof recip);
    f.read((char*)lut.data(),lut.size()*sizeof(Cell));
    assert(f && f.peek()==EOF);
    Group original;
    for(auto& row:rows){
        auto p=I(sqrt(row.q));
        assert(p*p==row.q);
        original.add(p);
    }
    constexpr unsigned n=1<<18;
    vector<U> xs(n);
    vector<I> valid(n),out(n),reference(n);
    mt19937_64 gen(47);
    for(auto& v:valid)v=gen()&mask;
    cout<<"case,round,method,milliseconds,passing\n";
    for(string test:{"dense","anchor","shuffled","outlier"}){
        // Progression through the known witness for positions 6 and 8.
        const U step=(test=="dense"?1:47ULL*47*887*887);
        const U start=2196376850869726373ULL/2-step*(n/2);
        for(I i=0;i<n;i++)xs[i]=start+step*i;
        if(test=="shuffled")shuffle(xs.begin(),xs.end(),gen);
        if(test=="outlier")xs.back()++;
        for(int round=-1;round<5;round++)for(int place=0;place<3;place++){
            int method=(round+1+place)%3;
            const char* name[]={"hand","scalar","auto"};
            auto t=chrono::steady_clock::now();
            if(method<2){
                for(unsigned i=0;i<n;i++){
                    I h=method?eval_mask(xs[i],rows,recip,lut.data()):original.hits(xs[i],scan_moduli);
                    out[i]=h|(I(popcount(h & valid[i])>=6)<<31);
                }
            }else{
                I seen=0;
                cpu_scan(n,xs.data(),valid.data(),rows,recip,lut.data(),
                         [&](I i,I h,bool pass){
                             assert(i==seen++);
                             out[i]=h|(I(pass)<<31);
                         });
                assert(seen==n);
            }
            auto ms=chrono::duration<double,milli>(chrono::steady_clock::now()-t).count();
            if(round<0 && place==0)reference=out;
            assert(out==reference);
            if(round>=0)cout<<test<<','<<round<<','<<name[method]<<','<<ms<<','
                <<count_if(out.begin(),out.end(),[](I x){return x>>31;})<<endl;
        }
    }
}
