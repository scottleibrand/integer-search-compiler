"""Build the input arrays and independent answers from a pinned public checkout."""
from pathlib import Path
from contextlib import redirect_stdout
from struct import pack
from bisect import bisect_left
from itertools import product
from time import perf_counter
from math import prod
import io,json,runpy,subprocess
from array import array
import jobs

REV='5f2c287da05faae72e0ac2b982b825dd97e15c3c'
FILES=('feedback/lower.py','feedback/witnesses.txt','radar/triangle/verify.py',
       'radar/triangle/charges.txt','aachen/charging/check.py','aachen/retiming/screen.py',
       'aachen/retiming/windows.json','aachen/tariffs/check.py','aachen/tariffs/prices.json',
       'aachen/tariffs/tight.json')

def extract(repo,root):
    for f in FILES:
        p=root/f
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(subprocess.check_output(['git','-C',repo,'show',REV+':applications/'+f]))

def fixture(root,out):
    assert array('I').itemsize==4 and pack('I',1)==b'\x01\0\0\0'
    results=[]
    def save(name,fn,values,expected,original,steps=1,width=1,depth=1):
        arr=array('I',values)
        ref=array('I',expected)
        assert len(arr)>0 and len(ref)>0
        if width==1:
            for k in {0,1,len(ref)-1,*range(0,len(ref),max(1,len(ref)//400))}:
                assert fn(k,arr)==ref[k],(name,k)
        dest=out/name
        dest.mkdir(exist_ok=True)
        (dest/'data.bin').write_bytes(arr.tobytes())
        (dest/'expected.bin').write_bytes(ref.tobytes())
        results.append((name,fn,len(ref),len(arr),steps,width,depth))
        print(f'{name} cases={len(ref)} inputWords={len(arr)} stages={steps} width={width} depth={depth} source_ms={original*1000:.3f}',flush=True)

    # Build the original witness relation using its own extraction code.
    f=root/'feedback/lower.py'
    src=f.read_text()
    split='    # Every shared alphabet'
    assert src.count(split)==1
    env={'__file__':str(f),'__name__':'witness_extraction'}
    exec(compile(src.split(split)[0]+'    return shared\n',str(f),'exec'),env)
    witnesses=sorted(env['checks'](),key=lambda r:r[0])
    data=[len(witnesses)]
    prev=None
    for p,x,y,v in witnesses:
        data.extend([int(p!=prev),2*x,2*y,v])
        prev=p
    begin=perf_counter()
    answers=[]
    for i in range(4**7):
        digits=[(i//(4**j))%4 for j in range(7)]
        seen={}
        for j,(p,x,y,v) in enumerate(witnesses,1):
            key=p,digits[x],digits[y]
            seen[key]=seen.get(key,2**31-1)&v
            if not seen[key]:break
        else:raise AssertionError('unexpected valid encoder')
        answers.append(j)
    save('codes',jobs.codes,data,answers,perf_counter()-begin)
    # Independent exact triangle verification, retaining each score and shifting negatives.
    mod=runpy.run_path(str(root/'radar/triangle/verify.py'))
    with redirect_stdout(io.StringIO()):_,C=mod['table']()
    pairs=mod['pairs']
    bias=max(0,-min(C.values()))
    for bit in (0,1):
        poss=[[w for w in range(32) if mod['valid'](w) and (w>>j)&1==bit] for j in range(5)]
        data=list(map(len,poss))
        for x in poss:data+=x+[0]*(32-len(x))
        data.extend(C[x,y,u,v]+bias for x,y in pairs for u in range(32) for v in range(32))
        begin=perf_counter()
        ref=array('I',(sum(C[x,y,V[y],V[x]] for x,y in pairs)+10*bias for V in product(*poss)))
        elapsed=perf_counter()-begin
        assert min(ref)>=10*bias and (len(ref),ref.count(10*bias))==[(316368,3277),(864000,164966)][bit]
        save('triangle'+str(bit),jobs.triangle,data,ref,elapsed)
    # Compare all three classifications and all surviving vectors to the original.
    mod=runpy.run_path(str(root/'aachen/retiming/screen.py'))
    G=mod['GRID']
    for family in ('code','table'):
        lines=mod['MODEL']['LINES'][family]
        win=json.loads((root/'aachen/retiming/windows.json').read_text())[family]
        data=[len(win)]
        ids={l:j for j,(l,*_) in enumerate(lines)}
        arcs=[]
        for x,y in [('14','24'),('16','24'),('24','14')]:
            l,r=ids[x],ids[y]
            _,s,_,_,d=lines[l]
            _,u,_,h,_=lines[r]
            arcs.append((l,r,u-s-d,h))
            data+=[l,r]+[(u+v-s-z-d)%h for z in G for v in G]
        data.extend(int(2*abs(z)<=line[3]) for line in lines for z in G)
        for spec in win:
            table,cap=mod['prices'](family,*spec)
            data+=[cap]+[row[z] for row in table for z in G]
        begin=perf_counter()
        counts,left=mod['vectors'](family)
        elapsed=perf_counter()-begin
        code={'printed rules':1,'Java':2,'both':3}
        survivors={k:set(v) for k,v in left.items()}
        ref=array('I')
        for v in product(G,repeat=8):
            waits=[(d+v[r]-v[l])%h for l,r,d,h in arcs]
            flag=0
            if max(waits)<=15:
                flag=int(min(waits)>=5)+2*int(all(abs(2*z)<=line[3] for z,line in zip(v,lines)))
            high=int(v in survivors['printed rules'])+2*int(v in survivors['Java'])
            assert (high==3)==(v in survivors['both'])
            ref.append(flag+4*high)
        for k,b in code.items():assert sum((x&b)==b for x in ref)==counts[k]
        save('shifts_'+family,jobs.shifts,data,ref,elapsed)
    # Reverse-time dynamic program. Units are thirds of one driving minute.
    ref=[];data=[1+5*349];depth=1;elapsed=0
    mod=runpy.run_path(str(root/'aachen/tariffs/check.py'))
    for name in ('prices','tight'):
        for q in json.loads((root/f'aachen/tariffs/{name}.json').read_text()):
            trips=mod['trips'](q['family'],q['shifts'])
            prices=q['prices']
            begin=perf_counter()
            ans=mod['best_route'](trips,prices)
            elapsed+=perf_counter()-begin
            assert ans==q['maximum'] and len(prices)==len(trips)<=349
            ref.append(ans)
            starts=[x[0] for x in trips]+[2200]
            n=len(trips)
            data.append(n)
            for j in reversed(range(n)):
                s,d,_=trips[j]
                k=bisect_left(starts,s+d)
                assert j<k<=n
                depth=max(depth,k-j+1)
                data.extend([min(1260,7*(starts[j+1]-s)),3*d,prices[j],n-k,min(1260,7*(starts[k]-s-d))])
            data.extend([0]*(5*(349-n)))
    save('charge',jobs.charge,data,ref,elapsed,350,1261,depth)
    return results
