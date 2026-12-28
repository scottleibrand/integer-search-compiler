// Equal classes have equal complete slices in every relevant term.
// Sorting compares actual values, and the smallest original index breaks ties.
static uint partition(const Cost* a, uint axis, uint* out, bool merge, uint mode) {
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

// Certification reads the representatives and multiplicities from the same
// routine as the solver, including the score-free feasibility reduction.
extern "C" __attribute__((visibility("default")))
int export_groups(const Cost* a,uint mode,uint merge,uint* out){
    try{
        uint at=dims;
        for(uint i=0;i<dims;++i){
            out[i]=partition(a,i,out+at,merge,mode);
            at+=2*sizes[i];
        }
        return 0;
    }catch(...){return 1;}
}
