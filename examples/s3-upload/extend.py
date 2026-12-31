"""Eight more 1 GiB pairs to scrutinize a possible throughput regression."""
import os
from compare import trial
for i in range(4,12):
    for v in ['unchanged','final'][::(-1 if i%2 else 1)]:
        os.environ['VARIANT']='client-'+v
        print(i+1,v,5000,50,trial(4,0,0,1024,5000,50),sep=',',flush=True)
