import csv, statistics as stats, sys
from pathlib import Path
def analyze(file):
    rows=list(csv.DictReader(Path(file).open()))
    groups={}
    for r in rows:
        assert r["concurrency"]=="5" and int(r["peak_per_file"])<=5
        k=tuple(r[f] for f in ('mbps','ms','stripes','compressed','input_mib'))
        groups.setdefault(k,{}).setdefault(r['variant'],[]).append(r)
    for k,vs in groups.items():
        assert len({(r['encoded'],r['parts']) for v in vs.values() for r in v})==1
        order=list(vs)
        assert len(vs)==2
        before,after=[vs[n] for n in order]
        assert len(before)==len(after)>=3
        def vals(rows):
            m=[int(x['peak_rss'])/1048576 for x in rows]
            t=[int(x['micros'])/1e6 for x in rows]
            speeds=[int(x['encoded'])/1048576/y for x,y in zip(rows,t)]
            return [stats.median(m),stats.median(speeds),min(speeds),max(speeds),max(int(x['peak_per_file']) for x in rows)]
        a,b=vals(before),vals(after)
        numbers=[*a,*b,100*(b[0]/a[0]-1),100*(b[1]/a[1]-1)]
        print(order[0],*k,len(before),*(round(z,1) for z in numbers),sep=',')
print('baseline,mbps,delay_ms,stripes,compressed,raw_mib,trials,old_peak_mib,old_mib_s,old_min,old_max,old_busy,new_peak_mib,new_mib_s,new_min,new_max,new_busy,rss_pct,rate_pct')
for f in sys.argv[1:]:
    analyze(f)
