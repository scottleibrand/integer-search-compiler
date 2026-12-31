"""Target the suspected short-run regression, alternating order within pairs."""
import os
from compare import trial
print('trial,variant,mbps,ms,stripes,concurrency,compressed,input_mib,encoded,peak_per_file,parts,peak_rss,micros',flush=True)
for i in range(10):
    for n,z,mib,rate,delay in [(4,0,256,5000,50)]+([(4,0,1024,5000,50),(16,1,1600,1000,10),(1,0,512,1000,30),(16,1,4096,1000,10)] if i<4 else []):
        order=['unchanged','final']
        for v in order[::(-1 if i%2 else 1)]:
            os.environ['VARIANT']='client-'+v
            print(i+1,v,rate,delay,trial(n,0,z,mib,rate,delay),sep=',',flush=True)
