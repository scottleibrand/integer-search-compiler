// Candidate generator only. All accepted outputs are independently checked.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;

int main(int argc,char** argv) {
    int steps = argc > 1 ? stoi(argv[1]) : 2000;
    int seed = argc > 2 ? stoi(argv[2]) : 123;
    string family, name;
    int n,d,k,lb,ub;
    while (cin>>family>>name>>n>>d>>k>>lb>>ub) {
        if(n<1 || n>500 || d<1 || d>10 || k<1 || k>n || steps<0 || steps>1000000)
            return 2;
        vector<int> cap(d), x(n*d);
        for (int& z:cap) if(!(cin>>z) || z<1 || z>1000) return 2;
        for (int& z:x) if(!(cin>>z) || z<0 || z>1000) return 2;
        mt19937 rng(seed);
        vector<int> order(n), bin(n), load(k*d);
        iota(order.begin(),order.end(),0);
        auto norm = [&](int i) {
            return inner_product(x.begin()+i*d,x.begin()+(i+1)*d,x.begin()+i*d,0);
        };
        shuffle(order.begin(),order.end(),rng);
        stable_sort(order.begin(),order.end(),[&](int a,int b){return norm(a)>norm(b);});
        auto add = [&](int i,int h,int sign){
            for(int j=0;j<d;j++) load[h*d+j]+=sign*x[i*d+j];
        };
        for(int i:order){
            long long best=1LL<<60; int b=0;
            for(int h=0;h<k;h++){
                long long cost=0;
                for(int j=0;j<d;j++){
                    long long a=load[h*d+j], z=a+x[i*d+j];
                    cost+=z*z-a*a+1000*max(0LL,z-cap[j]);
                }
                if(cost<best) best=cost,b=h;
            }
            bin[i]=b; add(i,b,1);
        }
        vector<int> hot, tabu(n);
        auto loss=[](long long z){return z>0?z*z+8*z:0;};
        for(int step=0;step<=steps;step++){
            hot.clear();
            for(int h=0;h<k;h++) for(int j=0;j<d;j++)
                if(load[h*d+j]>cap[j]) {hot.push_back(h);break;}
            if(hot.empty()){
                cout<<family<<" "<<name<<" "<<k;
                for(int h:bin) cout<<" "<<h;
                cout<<endl;
                break;
            }
            long long best=1LL<<60;
            int a=hot[rng()%hot.size()], u=-1,v=-1,b=-1, ties=0;
            // Exchange one item on an overloaded host with an item or empty slot.
            for(int i=0;i<n;i++) if(bin[i]==a){
                for(int q=0;q<n+k;q++){
                    int h=q<n?bin[q]:q-n;
                    if(h==a) continue;
                    long long diff=0;
                    for(int j=0;j<d;j++){
                        int z=x[i*d+j]-(q<n?x[q*d+j]:0);
                        int l=load[a*d+j]-cap[j], r=load[h*d+j]-cap[j];
                        diff+=loss(l-z)+loss(r+z)-loss(l)-loss(r);
                    }
                    if(diff>=0 && (tabu[i]>step || (q<n && tabu[q]>step))) diff+=100;
                    if(diff<best || (diff==best && rng()%++ties==0)){
                        if(diff<best) ties=1;
                        best=diff;u=i;v=q;b=h;
                    }
                }
            }
            if(u<0) break;
            auto move=[&](int i,int h){
                add(i,bin[i],-1);add(i,h,1);bin[i]=h;tabu[i]=step+2+rng()%7;
            };
            move(u,b);
            if(v<n) move(v,a);
        }
    }
}
