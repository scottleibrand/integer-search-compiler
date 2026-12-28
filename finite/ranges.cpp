// Threshold intervals on independent suffix totals. One mask per distinct
// subtotal. Bits for each pair of output metrics are contiguous and aligned.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <numeric>
#include <vector>
using I = std::int64_t;
using U = std::uint64_t;
using std::vector;

struct Bucket { int level, weight, begin, end; };

struct Index {
    vector<I> distinct;
    vector<U> masks;
    vector<int> dense;
    void accelerate(I& budget) {
        // Common small-integer case. Otherwise retain the sorted index.
        if (distinct.back()>=4096 || distinct.back()>=budget) return;
        dense.resize(distinct.back());
        budget-=dense.size();
        int k=0;
        for (int i=0;i<int(dense.size());++i) {
            if (i==distinct[k+1]) ++k;
            dense[i]=k;
        }
    }
    const U* lookup(I residual, int words) const {
        if (!dense.empty()) return masks.data()+I(dense[residual])*words;
        auto it = std::upper_bound(distinct.begin(), distinct.end(), residual);
        return masks.data() + (it-distinct.begin()-1)*words;
    }
};

struct Search {
    int n, m, cut, stride, words = 0;
    I budget;
    vector<const I*> blocks;
    vector<int> sizes;
    vector<Bucket> buckets;
    vector<Index> rules;
    vector<U> bits;
    vector<I> scratch;
    U* out;

    bool compile() {
        vector<I> tail(m+2, 0);
        int count = 1;
        for (int i=cut; i<n; ++i) {
            int old = count;
            count *= sizes[i];
            tail.resize(I(count)*(m+2));
            for (int k=count-1; k>=0; --k) {
                const I *row = blocks[i]+I(k/old)*(m+2);
                const I *src = tail.data()+I(k%old)*(m+2);
                I *dest = tail.data()+I(k)*(m+2);
                dest[0] = std::max(src[0], row[0]);
                for (int j=1;j<m+2;++j) dest[j] = src[j]+row[j];
            }
        }
        vector<int> ids(count), bit(count);
        std::iota(ids.begin(),ids.end(),0);
        auto key = [&](int k) {
            const I* v = tail.data()+I(k)*(m+2);
            return v[0]*stride+v[1];
        };
        std::sort(ids.begin(),ids.end(),[&](int a,int b){return key(a)<key(b);});
        for (int k=0;k<count;) {
            I t = key(ids[k]);
            int begin = words, p = 64*words;
            while (k<count && key(ids[k])==t) bit[ids[k++]] = p++;
            words = (p+63)/64;
            buckets.push_back({int(t/stride),int(t%stride),begin,words});
        }
        bits.resize(words);
        rules.resize(m);
        for (int j=0;j<m;++j) {
            auto value = [&](int k){return tail[I(k)*(m+2)+2+j];};
            std::sort(ids.begin(), ids.end(), [&](int a,int b){return value(a)<value(b);});
            auto& r = rules[j];
            std::fill(bits.begin(), bits.end(), 0);
            for (int k=0; k<count;) {
                I v = value(ids[k]);
                do {
                    int b = bit[ids[k++]];
                    bits[b/64] |= U(1)<<(b%64);
                } while (k<count && value(ids[k])==v);
                if ((budget-=words+1)<0) return false;
                r.distinct.push_back(v);
                r.masks.insert(r.masks.end(),bits.begin(),bits.end());
            }
        }
        for (auto& r:rules) r.accelerate(budget);
        // Full bucket masks include only real suffixes, never padding.
        std::fill(bits.begin(), bits.end(), 0);
        for (int b:bit) bits[b/64] |= U(1)<<(b%64);
        return true;
    }

    vector<U> work;
    void visit(int i,int level,int weight,const I* residual) {
        if (i<cut) {
            I* next = scratch.data()+I(i)*(m+1);
            const I* row = blocks[i];
            for (int k=0;k<sizes[i];++k,row+=m+2) {
                int j=0;
                for (;j<m;++j) {
                    next[j]=residual[j]-row[j+2];
                    if (next[j]<0) break;
                }
                if (j==m) visit(i+1,std::max(level,int(row[0])),weight+row[1],next);
            }
            return;
        }
        const U* src = bits.data();
        for (int j=0;j<m;++j) {
            const auto& r = rules[j];
            if (residual[j]>=r.distinct.back()) continue;
            // Every normalized suffix coordinate can independently attain 0.
            const U* mask = r.lookup(residual[j], words);
            if (src==bits.data()) { src=mask; continue; }
            U any=0;
            for (int p=0;p<words;++p) any |= work[p] = src[p] & mask[p];
            if (!any) return;
            src=work.data();
        }
        for (auto b:buckets) {
            int len=0;
            for (int p=b.begin;p<b.end;++p) len+=std::popcount(src[p]);
            out[std::max(level,b.level)*stride+weight+b.weight]+=len;
        }
    }
};

extern "C" __attribute__((visibility("default"))) int range_counts(
    int n, int m, int cut, int stride, int budget, const I *data, U *out) {
    try {
        Search s{};
        s.n=n; s.m=m; s.cut=cut; s.stride=stride; s.budget=budget; s.out=out;
        const I* cursor=data+m;
        for(int i=0;i<n;++i) {
            int size=*cursor++;
            s.sizes.push_back(size);
            s.blocks.push_back(cursor);
            cursor+=I(size)*(m+2);
        }
        if (!s.compile()) return 1;
        s.work.resize(s.words);
        s.scratch.resize(I(cut)*(m+1));
        s.visit(0,0,0,data);
        return 0;
    } catch (...) { return 1; }
}

// A Cartesian bitmap is prohibitive for wide products. In two dimensions,
// sort each half only once and move both horizontal cutoffs monotonically.
namespace {
struct Point { U x, y; };

vector<Point> partial(const U*& cursor, int axes) {
    vector<Point> a(1, {0,0});
    for (int i=0;i<axes;++i) {
        int len=*cursor++, old=int(a.size());
        a.resize(old*len);
        for (int j=len-1;j>=0;--j)
            for (int k=0;k<old;++k)
                a[j*old+k]={a[k].x+cursor[2*j], a[k].y+cursor[2*j+1]};
        cursor+=2*len;
    }
    std::sort(a.begin(),a.end(),[](Point u,Point v){return u.x<v.x;});
    return a;
}

// Probe extreme cutoffs first. An interrupted probe discards its count.
struct Probe {
    struct Axis { const U *data; U x, y; };
    vector<Axis> axes;
    const U* box;
    int fuel = 150000;
    U total = 0;
    bool count(std::size_t k, U x, U y, U dx, U dy, U ways) {
        if (--fuel<0) return false;
        if (x>box[1] || y>box[3] || x+dx<box[0] || y+dy<box[2]) return true;
        if (box[0]<=x && x+dx<=box[1] && box[2]<=y && y+dy<=box[3]) {
            total+=ways;
            return true;
        }
        const auto &a=axes[k];
        U size=a.data[0];
        for (U j=0;j<size;++j)
            if (!count(k+1,x+a.data[1+2*j],y+a.data[2+2*j],dx-a.x,dy-a.y,ways/size))
                return false;
        return true;
    }
    bool run(int n, const U *data) {
        box=data;
        const U* row=data+4;
        U dx=0,dy=0,ways=1;
        for(int i=0;i<n;++i) {
            U x=0,y=0;
            for(U j=0;j<row[0];++j) {
                x=std::max(x,row[1+2*j]);
                y=std::max(y,row[2+2*j]);
            }
            axes.push_back({row,x,y});
            dx+=x; dy+=y; ways*=row[0];
            row+=1+2*row[0];
        }
        auto weight=[&](const Axis& a) {
            return double(a.x)/std::max<U>(dx,1)+double(a.y)/std::max<U>(dy,1);
        };
        std::sort(axes.begin(),axes.end(),[&](const Axis& a,const Axis& b){
            return weight(a)>weight(b);
        });
        return count(0,0,0,dx,dy,ways);
    }
};

struct Frequencies {
    vector<int> tree;
    explicit Frequencies(int n):tree(n+1) {}
    void add(int i,int delta) {
        for (++i;i<int(tree.size());i+=i&-i) tree[i]+=delta;
    }
    int prefix(int k) const {
        int n=0;
        for (;k>0;k-=k&-k) n+=tree[k];
        return n;
    }
};
U sweep(const vector<Point>& left, vector<Point>& right, const U* data) {
    if (data[3]==0 && std::all_of(right.begin(),right.end(),[](Point p){return p.y==0;})) {
        std::size_t lo=0,hi=0;
        U total=0;
        for (auto it=left.rbegin();it!=left.rend();++it) {
            while (hi<right.size() && right[hi].x+it->x<=data[1]) ++hi;
            while (lo<hi && right[lo].x+it->x<data[0]) ++lo;
            if (it->y==0) total+=hi-lo;
        }
        return total;
    }
    vector<U> ys;
    ys.reserve(right.size());
    for (auto p:right) ys.push_back(p.y);
    std::sort(ys.begin(),ys.end());
    ys.erase(std::unique(ys.begin(),ys.end()),ys.end());
    auto rank = [&](U y){return std::lower_bound(ys.begin(),ys.end(),y)-ys.begin();};
    for(auto& p:right) p.y=rank(p.y);
    Frequencies counts(int(ys.size()));
    std::size_t lo=0,hi=0;
    U total=0;
    for (auto it=left.rbegin();it!=left.rend();++it) {
        while (hi<right.size() && right[hi].x+it->x<=data[1])
            counts.add(int(right[hi++].y),1);
        while (lo<hi && right[lo].x+it->x<data[0])
            counts.add(int(right[lo++].y),-1);
        if (hi==lo || data[3]<it->y) continue;
        int last=std::upper_bound(ys.begin(),ys.end(),data[3]-it->y)-ys.begin();
        total+=counts.prefix(last)-counts.prefix(int(rank(data[2]>it->y ? data[2]-it->y : 0)));
    }
    return total;
}

// Enumerate only partials still affordable in both coordinates.
struct SparseHalf {
    U a,b,limit,fuel;
    vector<Point> points;
    bool visit(const U* row,int n,U x,U y) {
        if (!n) {
            if (points.size()>=limit) return false;
            points.push_back({x,y});
            return true;
        }
        U size=row[0];
        const U* next=row+1+2*size;
        for(U i=0;i<size;++i) {
            if (!fuel--) return false;
            U u=row[1+2*i],v=row[2+2*i];
            if (u<=a-x && v<=b-y && !visit(next,n-1,x+u,y+v)) return false;
        }
        return true;
    }
    bool fill(const U*& cursor,int n) {
        if (!visit(cursor,n,0,0)) return false;
        for(int i=0;i<n;++i) cursor+=1+2*cursor[0];
        std::sort(points.begin(),points.end(),[](Point p,Point q){return p.x<q.x;});
        return true;
    }
};
} // namespace

extern "C" __attribute__((visibility("default"))) int sparse_count(
    int n,int cut,int limit,const U *data,U *out) {
    try {
        const U* cursor=data+4;
        SparseHalf left{data[1],data[3],U(limit),U(limit)*64,{}};
        SparseHalf right{data[1],data[3],U(limit),U(limit)*64,{}};
        if (!left.fill(cursor,cut) || !right.fill(cursor,n-cut)) return 1;
        *out=sweep(left.points,right.points,data);
        return 0;
    } catch (...) { return 1; }
}

extern "C" __attribute__((visibility("default"))) int box_count(
    int n,int cut,const U *data,U *out) {
    try {
        Probe probe;
        if (probe.run(n,data)) { *out=probe.total; return 0; }
        const U *cursor=data+4;
        auto left=partial(cursor,cut),right=partial(cursor,n-cut);
        *out=sweep(left,right,data);
        return 0;
    } catch (...) { return 1; }
}
