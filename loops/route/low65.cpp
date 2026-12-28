// Prime-square progressions for the first open doubling.
// The five rank cases at K=16 follow Towell & Shannon (Dec 20 2026).
// Here all centers live in the odd index, with one division per prime tuple.
// Extra positions can instead force two large primes into one of three groups.
#ifdef NDEBUG
#error Assertions are required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <chrono>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
#if defined(__AVX512DQ__) && !defined(PLAIN)
#include <immintrin.h>
#define WIDE
#endif
using namespace std;
using I=uint32_t;
using U=uint64_t;
using W=__uint128_t;
using Z=__int128_t;
#ifndef K
#define K 16
#endif
static_assert(K==16||K==18);
constexpr I mask=(1u<<K)-1;
constexpr I big=1u<<K;
constexpr U lim=numeric_limits<U>::max();
constexpr W cap=W(1)<<64;
enum Mode{A,D,B,C4,C5};
U readn(const char*s){
    size_t len;U x=stoull(s,&len);
    assert(len==string(s).size());
    return x;
}
U inverse(U v,U mod){
    Z a=v%mod,b=mod,x=1,y=0;
    while(b){
        Z q=a/b;
        a-=b*q;x-=y*q;
        swap(a,b);swap(x,y);
    }
    assert(a==1);
    U r=(x<0?x+mod:x);
    assert(W(r)*v%mod==1);
    return r;
}
struct Tune{
    U lo,span;I z,x,y,w,cut,shards,job;
    Tune(char**argv){
        lo=readn(argv[2]);span=readn(argv[3]);
        z=readn(argv[4]);x=readn(argv[5]);y=readn(argv[6]);w=readn(argv[7]);
        cut=readn(argv[8]);shards=readn(argv[9]);job=readn(argv[10]);
        assert(lo>=big/2&&span&&W(lo)+span<=cap);
        assert(5<=w&&w<=y&&y<=240&&y<=x&&x<=8000&&x<=z&&z<=1000000);
        assert(shards&&job<shards&&cut);
    }
};
struct Mod{
    U s,m;
    I offset;
    Mod(I p,I t):s(U(p)*p),m(lim/s),offset(t){}
    U rem(U x)const{
        U a=x-U((W(x)*m)>>64)*s;
        return a<s?a:a-s;
    }
    U shift(U x)const{
        U r=rem(x)*2+1;
        return r>=s?r-s:r;
    }
};
struct alignas(64) Batch{
    double square[8], reciprocal[8];
    Batch(){for(int i=0;i<8;i++){square[i]=1;reciprocal[i]=1;}}
    void add(I i,U s){square[i]=double(s);reciprocal[i]=1./double(s);}
};
struct Group{
    vector<Mod> ps;
    I tiny=0;
    vector<Batch> batches;
    vector<uint8_t> lookup;
    void add(I p){
        const U q=U(p)*p;
        const size_t n=ps.size();
        ps.emplace_back(p,lookup.size());
        if(q<big){
            assert(tiny==n&&lookup.size()+q<1u<<31);
            ++tiny;
            lookup.resize(lookup.size()+q,K);
            for(I b=1;b<=mask;b*=2){
                auto &r=lookup[ps.back().offset+2*b%q];
                assert(r==K);r=countr_zero(b);
            }
        }else{
            I i=(n-tiny)%8;
            if(!i)batches.emplace_back();
            batches.back().add(i,q);
        }
    }
    I small(U x,I count)const{
        I r=0;
        for(I i=0;i<min(tiny,count);++i){
            auto&q=ps[i];
            r|=1u<<lookup[q.offset+q.shift(x)];
        }
        return r&mask;
    }
    I large(U x,I count)const{
        if(count<=tiny)return 0;
#ifdef WIDE
        // Write n = H + e exactly and compute n - round(H/s)*s by FMA.
        // For s > 2^K the quotient error before rounding is < 1/2.
        // One adjustment in either direction then gives the exact residue.
        const double high=2.*double(x);
        const auto h=_mm512_set1_pd(high);
        const auto e=_mm512_set1_pd(double(Z(2*W(x)+1)-Z(high)));
        auto acc=_mm512_setzero_si512();
        for(I j=0;j<(count-tiny+7)/8;j++){
            auto& r=batches[j];
            auto d=_mm512_load_pd(r.square);
            auto q=_mm512_mul_pd(h,_mm512_load_pd(r.reciprocal));
            auto t=_mm512_maskz_roundscale_pd(255,q,_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
            auto z=_mm512_add_pd(_mm512_fnmadd_pd(t,d,h),e);
            z=_mm512_mask_add_pd(z,_mm512_cmp_pd_mask(z,_mm512_setzero_pd(),_CMP_LT_OQ),z,d);
            z=_mm512_mask_sub_pd(z,_mm512_cmp_pd_mask(z,d,_CMP_GE_OQ),z,d);
            auto a=_mm512_maskz_cvttpd_epi64(255,z);
            auto b=_mm512_sub_epi64(a,_mm512_set1_epi64(1));
            auto ok=_mm512_testn_epi64_mask(a,b)&_mm512_cmple_epu64_mask(a,_mm512_set1_epi64(big));
            if((j+1)*8>count-tiny)ok&=(1u<<(count-tiny-j*8))-1;
            acc=_mm512_mask_or_epi64(acc,ok,acc,a);
        }
        alignas(64) U v[8];
        _mm512_store_si512(v,acc);
        U z=0;for(U a:v)z|=a;
        return I(z>>1);
#else
        I r=0;
        for(I i=tiny;i<count;++i){
            U a=ps[i].shift(x);
            if(a<=big&&has_single_bit(a))r|=I(a>>1);
        }
        return r;
#endif
    }
    I hits(U x,I n)const{return small(x,n)|large(x,n);}
};
constexpr int dg=K==16?3:4,ag=K==16?1:3;
struct Sieve{
    Group all,g[dg];
    I n=0,nx=0,ny=0,nw=0;
    explicit Sieve(const Tune&t){
        vector<bool> marked(t.z+1);
        for(I p=3;p<=t.z;p+=2){
            if(marked[p])continue;
            for(U j=U(p)*p;j<=t.z;j+=2*p)marked[j]=true;
            if(p==3)continue;
            if(p<=t.w)nw++;
            if(p<=t.y)ny++;
            if(p<=t.x)nx++;
            else g[(n-nx)%dg].add(p);
            ++n;all.add(p);
        }
        assert(nx>=ny&&ny>=nw&&nw>0);
    }
    I full(U x)const{
        I a=all.hits(x,n);
        U b=(2*(x%9)+1)%9;
        for(I v=1;v<=mask;v*=2)if(2*v%9==b)a|=v;
        return a;
    }
};
// Slot j in [0,len) has root residue (2^i - base) * step^{-1} mod s.
// The transform (2*x+1)/2 is interpreted modulo each odd square.
struct alignas(64) Roots{
    alignas(64) I table[16];
    I rest[2]{};
    Mod q; I u;
    Roots(const Mod& b,U step):q(b),u(inverse(step,b.s)){
        assert(b.s<(1u<<31));
        I cur=u;
        for(I i=0;i<K;i++){
            if(i<16)table[i]=cur;
            else rest[i-16]=cur;
            cur*=2;if(cur>=q.s)cur-=q.s;
        }
    }
    template<bool Fast> void apply(U x,I valid,I len,uint8_t* buf)const{
        I s=I(q.s);
        U h=q.rem(x)+(s+1)/2;
        I b=q.rem(h*u);
#ifdef WIDE
        if constexpr(Fast){
            auto offset=_mm512_sub_epi32(_mm512_load_si512(table),_mm512_set1_epi32(b));
            auto first=_mm512_maskz_min_epu32(65535,offset,_mm512_add_epi32(offset,_mm512_set1_epi32(s)));
            I mask0=_mm512_cmplt_epu32_mask(first,_mm512_set1_epi32(len))&valid;
            if(mask0){
                alignas(64) I tmp[16];
                _mm512_store_si512(tmp,first);
                for(I a=mask0;a;a&=a-1){
                    I pos=tmp[countr_zero(a)];
                    for(;pos<len;pos+=s)++buf[pos];
                }
            }
            valid&=~65535u;
        }
#endif
        for(I a=valid;a;a&=a-1){
            I i=countr_zero(a);
            I pos=(i<16?table[i]:rest[i-16])-b;
            if(pos>=s)pos+=s;
            for(;pos<len;pos+=s)++buf[pos];
        }
    }
};

struct Totals{
    U tuples=0,assign=0,nonempty=0,visited=0,first=0,direct=0,roots=0,passed=0,full=0;
    vector<pair<U,I>> out;
    void print()const{
        cout<<' '<<tuples<<' '<<assign<<' '<<nonempty<<' '<<visited<<' '<<first
            <<' '<<direct<<' '<<roots<<' '<<passed<<' '<<full<<' '<<out.size();
    }
};
template<Mode F>struct Search{
    const Tune&t;
    const Sieve&s;
    static constexpr int depth=F==C4?4:F==C5?5:F==B?3:2;
    static constexpr bool c=F==C4||F==C5;
    static constexpr I need=F==D?1:F==A?6:F==B?8:9-depth;
    static constexpr I skip=F==A||F==B?2:0;
    static constexpr I stride=F==A?ag:F==D?dg:1;
    static constexpr I seed=0;
    Totals o;
    array<I,depth> idx;
    array<array<W,K>,depth> coeff;
    W period;
    U baseLen,extra;
    vector<Roots> rr;
    vector<uint8_t> buf;
    const Group* group;
    I available;
    Search(const Tune &par,const Sieve&ps):t(par),s(ps){}
    void candidate(U x){
        ++o.passed;
        if constexpr(c||F==A)if(popcount(s.all.hits(x,s.nx))<(c?11:6))return;
        ++o.full;
        I u=s.full(x);
        if(popcount(u)>=K-1)o.out.emplace_back(x,u);
    }
    void row(W offset,I valid){
        ++o.assign;
        U len=baseLen+(offset<extra);
        if(!len)return;
        U x=t.lo+U(offset),delta=U(period);
        o.visited+=len;o.first+=x;++o.nonempty;
        if(len<=t.cut){
            o.direct+=len;
            for(U a=0;a<len;++a){
                U y=x+a*delta;
                I hit=group->hits(y,available);
                if(popcount(hit&valid)>=int(need))candidate(y);
            }
            return;
        }
        assert(period<=lim&&len<50000000);
        if(rr.empty()){
            for(I i=skip;i<available;++i)rr.emplace_back(group->ps[i],delta);
        }
        o.roots+=rr.size();
        buf.assign(len,uint8_t(seed));
        for(const auto&r:rr)r.apply<true>(x,valid,I(len),buf.data());
        for(U a=0;a<len;){
#ifdef WIDE
            if(a+64<=len){
                auto v=_mm512_loadu_si512(buf.data()+a);
                U high=_mm512_cmpge_epu8_mask(v,_mm512_set1_epi8(need-skip));
                for(;high;high&=high-1)candidate(x+delta*(a+countr_zero(high)));
                a+=64;continue;
            }
#endif
            if(buf[a]>=need-skip)candidate(x+delta*a);
            ++a;
        }
    }
    template<int J>void attach(W offset,I valid){
        for(I a=valid;a;a&=a-1){
            I i=countr_zero(a);
            W w=offset+coeff[J][i];
            if(w>=period)w-=period;
            I newValid=valid^(1u<<i);
            if constexpr(J==depth-1)row(w,newValid);
            else attach<J+1>(w,newValid);
        }
    }
    void tuple(){
        ++o.tuples;
        I last=idx.back();
        if constexpr(F==D){
            group=&s.g[(last-s.nx)%dg];
            available=(last-s.nx)/dg;
        }else{
            group=&s.all;
            available=F==A?s.nx:last;
        }
        assert(available>=need);
        rr.clear();
        period=1;
        for(auto i:idx)period*=s.all.ps[i].s;
        baseLen=U(t.span/period);
        extra=t.span-baseLen*period;
        for(I i=0;i<depth;i++){
            U q=s.all.ps[idx[i]].s;
            W M=period/q;
            W g=M*inverse(M%q,q);
            for(auto &f:coeff[i]){
                f=g;g*=2;if(g>=period)g-=period;
            }
        }
        W offset=period/2+period-t.lo%period;
        if(offset>=period)offset-=period;
        attach<0>(offset,mask);
    }
    template<int J>void enumerate(I upper,U key){
        I lower=F==A?s.nx:F==D?s.nx+dg:F==B?s.ny:F==C4?max(s.nw,5u):4u;
        if constexpr(F==C5&&J==3)upper=min(upper,s.nw);
        if(upper<lower+stride)return;
        for(I i=upper-stride;;i-=stride){
            idx[J]=i;
            U next=65537*key+(i+1);
            if constexpr(J+1<depth)enumerate<J+1>(i,next);
            else{
                U z=next;
                z^=z>>30;z*=0xbf58476d1ce4e5b9ULL;
                z^=z>>27;z*=0x94d049bb133111ebULL;z^=z>>31;
                if(z%t.shards==t.job)tuple();
            }
            if(i<lower+stride)break;
        }
    }
    void run(){
        auto begin=chrono::steady_clock::now();
        const I last=F==A||F==D?s.n:F==B?s.nx:s.ny;
        for(I i=0;i<last;i++){idx[0]=i;enumerate<1>(i,i+1);}
        cout<<"K"<<K<<" "<<F<<" "<<t.job<<" "<<t.shards<<' '<<t.lo<<' '<<t.span
            <<' '<<t.z<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.cut;
        o.print();
        cout<<' '<<chrono::duration<double>(chrono::steady_clock::now()-begin).count();
        for(auto [x,m]:o.out)cout<<" "<<x<<"/"<<m;
        cout<<endl;
    }
};
#ifndef UNIT_LOW
int main(int argc,char**argv){
    assert(argc==11);
    Tune t(argv);
    Sieve s(t);
    string m=argv[1];
    if(m!="D")assert(s.ny>=9&&s.nx>=11);
    if(m=="A")Search<A>(t,s).run();
    else if(m=="D")Search<D>(t,s).run();
    else if(m=="B")Search<B>(t,s).run();
    else if(m=="C4")Search<C4>(t,s).run();
    else if(m=="C5")Search<C5>(t,s).run();
    else assert(false);
}
#endif
