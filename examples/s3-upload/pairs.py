"""Show paired differences, including slower and higher-memory runs."""
import csv
from statistics import median
from collections import defaultdict

cases = defaultdict(dict)
with open('confirm.csv') as src:
    for row in csv.DictReader(src):
        trial = int(row['trial'])
        d = cases[row['input_mib']].setdefault(trial,{})
        assert row['variant'] not in d
        d[row['variant']] = row
assert {int(k):len(v) for k,v in cases.items()} == {256:10,1024:12,1600:4,512:4,4096:4}
print('raw_mib,n,rss_savings_median_mib,min_saved,max_saved,speed_delta_median_pct,min_speed_delta,max_speed_delta,faster,lower_rss')
for size, pairs in cases.items():
    mem, speed = [], []
    for pair in pairs.values():
        a,b = pair['unchanged'],pair['final']
        for key in 'mbps ms stripes concurrency compressed encoded parts'.split():
            assert a[key] == b[key]
        mem.append((int(a['peak_rss'])-int(b['peak_rss']))/2**20)
        speed.append(100*(int(a['micros'])/int(b['micros'])-1))
    print(size,len(pairs),*(round(f(v),1) for v in (mem,speed) for f in (median,min,max)),sum(x>0 for x in speed),sum(x>0 for x in mem),sep=',')
