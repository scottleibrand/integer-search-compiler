// Independently written native controls for the packed inputs. No generated functions.
#pragma once
static uint codes(uint id,const uint* a,uint*){
    uint allowed[16];
    for(uint i=0;i<a[0];++i){
        const uint* row=a+1+4*i;
        if(row[0]) std::fill_n(allowed,16,0x7fffffffU);
        uint x=(id>>row[1])&3, y=(id>>row[2])&3;
        if(!(allowed[4*x+y]&=row[3]))return i+1;
    }
    return 0;
}
static uint triangle(uint id,const uint* a,uint*){
    uint v[5],sum=0;
    for(int j=4;j>=0;--j){
        v[j]=a[5+j*32+id%a[j]];
        id/=a[j];
    }
    const uint* w=a+165;
    for(int j=0;j<4;++j)for(int k=j+1;k<5;++k,w+=1024)
        sum+=w[(v[k]<<5)+v[j]];
    return sum;
}
static uint shifts(uint id,const uint* a,uint*){
    uint z[8];
    for(int j=7;j>=0;--j){z[j]=id%5;id/=5;}
    uint flags=3;
    for(int j=0;j<3;j++){
        const uint* arc=a+1+27*j;
        uint w=arc[2+5*z[arc[0]]+z[arc[1]]];
        if(w>15)return 0;
        if(w<5)flags&=2;
    }
    for(int j=0;j<8;j++)if(!a[82+5*j+z[j]]){flags&=1;break;}
    if(!flags)return 0;
    const uint* w=a+122;
    for(uint j=0;j<a[0];++j,w+=41){
        uint load=0;
        for(int k=0;k<8;k++)load+=w[1+5*k+z[k]];
        if(load>w[0])return flags;
    }
    return 5*flags;
}
// Full, uncompressed table. Match the published skip/take recurrence, including padding.
static uint charge(uint id,const uint* a,uint* state){
    constexpr int w=1261;
    std::fill_n(state,w,0u);
    const uint* row=a+1+id*a[0];
    for(uint j=1;j<=349;j++){
        uint* dst=state+w*j;
        if(j>row[0]){std::copy_n(dst-w,w,dst);continue;}
        const uint* p=row+1+5*(j-1);
        const uint* next=dst-w;
        std::copy(next+p[0],next+w,dst);
        std::fill(dst+w-p[0],dst+w,next[w-1]);
        const uint* future=state+w*p[3];
        for(uint c=p[1];c<w;c++)dst[c]=std::max(dst[c],p[2]+future[std::min(1260u,c-p[1]+p[4])]);
    }
    return state[w*350-1];
}

// Additional native controls. Use the same history depth as generated code.
// The tuned version splits the two saturating reads explicitly.
// Give the hand-written loop the same nonalias promise as row_segments.
// Preflight ensures both rows precede j and are retained in different
// slots from dst. They can alias each other.
static inline void tuned_row(uint* __restrict dst,const uint* next,
                             const uint* future,const uint* __restrict p){
    constexpr uint w=1261;
    uint skipEnd=w-p[0],start=std::min(p[1],w);
    uint takeEnd=std::min(w,start+w-p[4]);
    uint c=0;
    for(;c<std::min(skipEnd,start);c++)dst[c]=next[c+p[0]];
    for(;c<start;c++)dst[c]=next[w-1];
    for(;c<std::min(skipEnd,takeEnd);c++)dst[c]=std::max(next[c+p[0]],future[c-start+p[4]]+p[2]);
    for(;c<skipEnd;c++)dst[c]=std::max(next[c+p[0]],future[w-1]+p[2]);
    for(;c<takeEnd;c++)dst[c]=std::max(next[w-1],future[c-start+p[4]]+p[2]);
    for(;c<w;c++)dst[c]=std::max(next[w-1],future[w-1]+p[2]);
}
template<bool tune>
static uint charge_matched(uint id,const uint* a,uint* state,uint depth){
    constexpr uint w=1261;
    std::fill_n(state,w,0u);
    const uint* row=a+1+id*a[0];
    for(uint j=1;j<=349;j++){
        uint* dst=state+w*(j%depth);
        const uint* next=state+w*((j-1)%depth);
        if(j>row[0]){std::copy_n(next,w,dst);continue;}
        const uint* p=row+1+5*(j-1);
        const uint* future=state+w*(p[3]%depth);
        if constexpr(!tune){
            std::copy(next+p[0],next+w,dst);
            std::fill(dst+w-p[0],dst+w,next[w-1]);
            for(uint c=p[1];c<w;c++)dst[c]=std::max(dst[c],p[2]+future[std::min(w-1,c-p[1]+p[4])]);
        }else{
            tuned_row(dst,next,future,p);
        }
    }
    return state[(349%depth)*w+w-1];
}
