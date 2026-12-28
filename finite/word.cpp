// The ABI is internal to finite.word. All counts use unsigned arithmetic.
// Layout, lengths, filters and loop bounds stay exact.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
#define API extern "C" __attribute__((visibility("default")))

template<class T>
static void prefix(int k, int d, const int* steps, bool lift, bool single, U* result) {
    std::vector<T> a(k+1,1), b(k+1);
    for (int i=0; i<d; ++i) {
        int w=steps[2*i], shift=steps[2*i+1];
        int j=0;
        // Both source and target rows are live during subtraction.
        for (; j<w; ++j) b[j]=a[j];
        for (; j<shift; ++j) b[j]=a[j]+b[j-w];
        for (; j<=k; ++j) b[j]=a[j]+b[j-w]-a[j-shift];
        a.swap(b);
    }
    if (lift) {
        // Each descent denotes one carry if all increments fit.
        U last=0, high=0;
        for (int j=0; j<=k; ++j) {
            U low=U(a[j]);
            high+=low<last;
            last=low;
            if (!single) { result[j]=low; result[k+1+j]=high; }
        }
        if (single) { result[0]=last; result[1]=high; }
    } else {
        int start=single?k:0;
        for (int j=start; j<=k; ++j) result[j-start]=U(a[j]);
        if constexpr (sizeof(T)>8)
            for (int j=start; j<=k; ++j) result[k+1-start+j-start]=U(a[j]>>64);
    }
}

API int word_prefix(int k, int d, const int* steps, int bits, int lift, int single, U* result) {
    try {
        if (bits==64) prefix<U>(k,d,steps,lift,single,result);
        else prefix<W>(k,d,steps,false,single,result);
        return 0;
    } catch (...) { return -1; }
}

// Core masks are stored together with precomputed bans for groups of connected
// corrections. Each group has one color mask and one small signed polynomial.
constexpr int terms=9, colors=16, chunks=5;
struct Group {
    int s, begin, end;
    std::array<int,terms> coeff;
};
struct Row {
    int count;
    const U *data;
};
template<class T>
struct Pairs {
    int k, size, blocks, depth;
    const U *limit;
    std::vector<Row> rows;
    std::vector<Group> groups;
    std::vector<T> totals;
    using Poly = std::array<T,terms>;
    std::vector<U> scratch;

    void accumulate(int h,T weight,const U *bans) {
        Poly f[colors]{};
        for (auto& g:groups) {
            int n=0;
            for (int j=g.begin;j<g.end;++j)
                n+=std::popcount(limit[j] & ~bans[j]);
            for (int r=2;r<=2*std::popcount(unsigned(g.s));++r)
                f[g.s][r]+=T(n)*T(g.coeff[r]);
        }
        // K(A) is needed unchanged for each proper subset.
        Poly orig[colors];
        std::copy_n(f,size,orig);
        totals[h*terms]+=weight;
        for (int s=1;s<size;++s) {
            for (int a=(s-1)&s;a;a=(a-1)&s) {
                if (!(a & (s&-s))) continue;
                int b=s-a;
                for (int i=2;i<=2*std::popcount(unsigned(a));++i)
                    for (int j=2;j<=2*std::popcount(unsigned(b));++j)
                        f[s][i+j]+=orig[a][i]*f[b][j];
            }
            for (int r=2;r<=2*std::popcount(unsigned(s));++r)
                totals[(s*(k+1)+h)*terms+r]+=weight*f[s][r];
        }
    }
    void visit(int row,T weight,const U* prev) {
        auto [count,p]=rows[row];
        auto* dst=scratch.data()+(row+1)*(blocks+chunks);
        for (int i=0;i<count;++i,p+=1+chunks+blocks) {
            for (int j=0;j<chunks+blocks;++j) dst[j]=prev[j]|p[1+j];
            T w=weight*p[0];
            if (row+1<depth) visit(row+1,w,dst);
            else {
                int h=0;
                for (int j=0;j<chunks;++j) h+=std::popcount(dst[j]);
                accumulate(h,w,dst+chunks);
            }
        }
    }
    // Optional alternate lowering. Evaluate in the binomial moment basis
    // for open positions. Translate the polynomial by -1 in place.
    std::vector<T> moments(const U* q) const {
        std::vector<std::vector<T>> choose(k+1,std::vector<T>(k+1));
        for (int i=0;i<=k;++i) {
            choose[i][0]=1;
            for (int j=1;j<=i;++j)
                choose[i][j]=choose[i-1][j-1]+choose[i-1][j];
        }
        std::vector<T> out(k+1);
        for (int s=0;s<size;++s) {
            std::vector<T> a(k+1);
            for (int h=0;h<=k;++h)
                for (int r=0;r<=std::min(2*std::popcount(unsigned(s)),k-h);++r) {
                    T c=totals[(s*(k+1)+h)*terms+r];
                    for (int j=r;j<=k-h;++j) a[j]+=c*choose[k-h-r][j-r];
                }
            for (int i=0;q[i];++i) {
                if (i<4 && (s&(1<<i))) continue;
                for (int j=0;j<=k;++j) a[j]*=T(q[i])-j;
            }
            for (int j=0;j<=k;++j) out[j]+=a[j];
        }
        for (int i=0;i<k;++i)
            for (int j=k-1;j>=i;--j) out[j]-=out[j+1];
        std::reverse(out.begin(),out.end());
        return out;
    }
    void run(const int* meta,const U* data,const U* q,U* result) {
        bool alternate=*meta++;
        int count=*meta++;
        for (int i=0;i<count;++i) {
            Group g;
            g.s=*meta++; g.begin=*meta++; g.end=*meta++;
            for (auto& c:g.coeff) c=*meta++;
            groups.push_back(g);
        }
        for (int i=0;i<depth;++i) {
            int n=*meta++;
            rows.push_back({n,data});
            data+=n*(chunks+blocks+1);
        }
        scratch.resize((depth+1)*(chunks+blocks));
        totals.resize(size*(k+1)*terms);
        visit(0,1,scratch.data());
        auto out=alternate ? moments(q) : differences(q);
        for (int j=0;j<=k;++j) {
            result[j]=U(out[j]);
            if constexpr (sizeof(T)>8) result[k+1+j]=U(out[j]>>64);
        }
    }
    std::vector<T> differences(const U* q) const {
        // Expand (1-x)^r instead of forming huge binomial moments.
        T diff[terms][terms]{};
        diff[0][0]=1;
        for (int r=1;r<terms;++r) {
            diff[r][0]=1;
            for (int j=1;j<=r;++j) diff[r][j]=diff[r-1][j]-diff[r-1][j-1];
        }
        std::vector<T> out(k+1);
        for (int s=0;s<size;++s) {
            std::vector<T> a(k+1);
            for (int h=0;h<=k;++h)
                for (int r=0;r<=std::min(2*std::popcount(unsigned(s)),k-h);++r) {
                    T c=totals[(s*(k+1)+h)*terms+r];
                    for (int j=0;j<=r;++j) a[h+j]+=c*diff[r][j];
                }
            for (int i=0; q[i]; ++i) {
                if (i<4 && (s&(1<<i))) continue;
                for (int j=k;j>=0;--j)
                    a[j]=a[j]*(T(q[i])-k+j)+(j?a[j-1]*(k-j+1):0);
            }
            for (int j=0;j<=k;++j) out[j]+=a[j];
        }
        return out;
    }
};

template<class T>
static void pairs(int k,int size,int blocks,int depth,const U* limit,
                  const int* meta,const U* data,const U* q,U* result) {
    Pairs<T> job{};
    job.k=k; job.size=size; job.blocks=blocks; job.depth=depth; job.limit=limit;
    job.run(meta,data,q,result);
}
API int word_pairs(int k,int size,int blocks,int depth,const U* limit,
                   const int* meta,const U* data,const U* q,U* result,int bits) {
    try {
        if (bits==64) pairs<U>(k,size,blocks,depth,limit,meta,data,q,result);
        else pairs<W>(k,size,blocks,depth,limit,meta,data,q,result);
        return 0;
    } catch (...) { return -1; }
}

// A shared Gaussian-binomial prefix. With width == last there is no
// numerator shift through last. Otherwise all consumers use this width.
// Intermediate operations are modulo 2^128. The final row is exact since
// the caller checked binom(m+width,m) < 2^128.
API int word_ranks(int m, int width, int last, int size, const U* queries, U* out) {
    if (m<1 || m>128 || width<1 || width>last || last>=100000 || size<0) return 1;
    try {
        std::vector<W> row(last+1,1);
        for (int w=1; w<=m; ++w) {
            for (int j=w; j<=last; ++j) row[j]+=row[j-w];
            for (int j=last; j>=width+w; --j) row[j]-=row[j-width-w];
        }
        for (int i=0; i<size; ++i, queries+=5, out+=2) {
            if (queries[0]>U(last) || queries[1]>U(last)) return 1;
            const int n=int(queries[0]), k=int(queries[1]);
            if (width!=last ? n!=width : k>2*n+2) return 1;
            auto value = [&](int x) {
                W v=row[x];
                if (width==last)
                    for (int j=std::max(0,x-n-m); j<x-n; ++j) v-=row[j];
                return v;
            };
            W answer;
            if (queries[2]) {
                const W allowed=(W(queries[4])<<64) | queries[3];
                int lo=0,hi=k+1;
                while (lo<hi) {
                    int mid=(lo+hi)/2;
                    if (value(mid)>allowed) hi=mid;
                    else lo=mid+1;
                }
                answer=lo;
            } else answer=value(k);
            out[0]=U(answer);
            out[1]=U(answer>>64);
        }
        return 0;
    } catch (const std::bad_alloc&) { return 2; }
}

// The initial window ends at target zero. Appending a bit interleaves
// zeros, applies each (1+x^w) once, then retains the new window.
template<class T>
static void binary_window(U n, int d, const int* weights, int width, U* result) {
    std::vector<T> row(width,0), scratch(2*width);
    row.back()=1;
    for (int i=int(std::bit_width(n))-1; i>=0; --i) {
        for (int j=0; j<width; ++j) {
            scratch[2*j]=row[j];
            scratch[2*j+1]=0;
        }
        for (int j=0; j<d; ++j)
            for (int k=2*width-1; k>=weights[j]; --k)
                scratch[k]+=scratch[k-weights[j]];
        int start=width-1+int((n>>i)&1);
        std::copy_n(scratch.begin()+start,width,row.begin());
    }
    for (int i=0; i<width; ++i) {
        result[i]=U(row[i]);
        if constexpr (sizeof(T)>8) result[i+width]=U(row[i]>>64);
    }
}

API int word_weighted(U n, int d, const int* weights, int width, int bits, U* result) {
    if (width<=0 || width>1000000 || d<=0 || d>width ||
        (bits!=64 && bits!=128) || U(d)*std::bit_width(n)>=U(bits)) return 1;
    int sum=0;
    for (int j=0; j<d; ++j) {
        if (weights[j]<1 || weights[j]>width-sum) return 1;
        sum+=weights[j];
    }
    if (sum!=width) return 1;
    try {
        if (bits==64) binary_window<U>(n,d,weights,width,result);
        else binary_window<W>(n,d,weights,width,result);
        return 0;
    } catch (const std::bad_alloc&) { return 2; }
}
