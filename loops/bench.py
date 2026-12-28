"""Emit C++ and Metal, then compile and run the two implementations beside the originals."""
from pathlib import Path
import sys, subprocess, tempfile, time, hashlib, argparse
from lowering import parse,prime
root=Path(__file__).resolve().parent
route=root.parents[1]/'metal'/'route'
def swap(s,old,new):
    if s.count(old)!=1:raise ValueError('unexpected upstream code: '+old)
    return s.replace(old,new)

def generate(dest,limit,route=route):
    plan=parse((root/'search.py').read_text()).plan([i for i in range(5,limit+1) if prime(i)])
    plan.write(dest)
    src=(route/'low65.cpp').read_bytes()
    if hashlib.sha256(src).hexdigest()!='17dea7c9fe67a81862f85fc62e62dd3c52871b2b532280e3a18b2519af18f4e5':
        raise ValueError('low65.cpp changed')
    src=src.decode().replace('r.apply<true>','r.template apply<true>')
    src=swap(src,'template<Mode F>struct Search{','''static void generated_collect(void*,U,I);
template<Mode F>struct Search{
    void* batch=nullptr;void* generated=nullptr;bool includeLong=false;''')
    src=swap(src,'void candidate(U x){','''void candidate(U x){
        if(includeLong){generated_collect(generated,x,mask);return;}''')
    src=swap(src,'I hit=group->hits(y,available);','''if(batch){collect(batch,y,valid);continue;}
                if(generated){generated_collect(generated,y,valid);continue;}
                I hit=group->hits(y,available);''')
    (dest/'low.hpp').write_text(src)
    host=(route/'route.mm').read_text()
    host=swap(host,'struct Result {',f'''#define GENERATED_PRIMES {len(plan.qs)}
#include "bridge.mm"
struct Result {{''')
    host=swap(host,'if(mode){batch=','''unique_ptr<CompiledBatch> cb;
            if(mode>=3){
                cb=make_unique<CompiledBatch>(a,*gp,mode,audit);a.generated=cb.get();
                a.includeLong=mode<6;
            }else if(mode){batch=''')
    host=swap(host,'if(mode)batch->flush();','if(cb)cb->flush();else if(batch)batch->flush();')
    host=swap(host,'assert(argc==5||argc==6);','assert(argc==8);')
    host=swap(host,'if(argc==6)p[8]=argv[5];','p[8]=argv[5];')
    host=swap(host,'double t2=now();','''double t2=now();
    Specialization spec(gpu,s);compiled=&spec;double t3=now();
    cout<<"generated setup ms "<<(t3-t2)*1000<<endl;''')
    host=host[:host.index('    Totals ref;')]+'''
    string modes=argv[6],audits=argv[7];
    assert(!modes.empty() && modes.front()=='0');
    Totals ref;
    for(int b=0;b<rounds;b++)for(size_t z=0;z<modes.size();z++){
        int m=modes[(z+b)%modes.size()]-'0';assert(m>=0&&m<=8);
        auto res=runSearch(t,s,gpu,m,workers,l,r,false);
        if(b==0&&z==0){ref=res.t;cout<<"counts";ref.print();cout<<endl;}
        assert(same(ref,res.t));
        cout<<"time "<<b<<" "<<m<<" "<<res.ms<<endl;
    }
    for(char code:audits){
        int m=code-'0';assert(m>=1&&m<=8);
        assert(same(ref,runSearch(t,s,gpu,m,workers,l,r,true).t));
        cout<<"mask audit "<<m<<" passed"<<endl;
    }
''' +host[host.index('    if(!l&&r==512){'):]
    (dest/'bench.mm').write_text(host)
    return plan

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('rounds',type=int);ap.add_argument('workers',type=int)
    ap.add_argument('left',type=int);ap.add_argument('right',type=int)
    ap.add_argument('cut',type=int)
    ap.add_argument('--modes',default='012345')
    ap.add_argument('--audit',default='345')
    ap.add_argument('--route',type=Path,default=route,help='directory containing low65.cpp and route.mm')
    args=ap.parse_args()
    if not __debug__:raise RuntimeError('requires assertions')
    if not all((args.route/name).is_file() for name in ('low65.cpp','route.mm')):
        ap.error('pass --route DIR with the optional historical benchmark sources')
    with tempfile.TemporaryDirectory() as d:
        dest=Path(d)
        t=time.perf_counter()
        plan=generate(dest,41 if (args.left,args.right)==(47,888) else 1600,args.route)
        print('compile plan',len(plan.rows),'moduli,',plan.split,'tables,',len(plan.lookup),
              'slots, emit ms',round(1000*(time.perf_counter()-t),3),flush=True)
        t=time.perf_counter()
        subprocess.run(['xcrun','clang++','-O3','-march=native','-std=c++20','-fobjc-arc','-fblocks',
                        '-framework','Foundation','-framework','Metal','-I'+str(root),'-I'+d,
                        'bench.mm','-o','bench'],cwd=d,check=True)
        print('combined clang seconds',round(time.perf_counter()-t,3),flush=True)
        subprocess.run(['./bench',*map(str,(args.rounds,args.workers,args.left,args.right,args.cut)),
                        args.modes,args.audit],cwd=d,check=True)
if __name__=='__main__':main()
