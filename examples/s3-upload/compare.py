import os, subprocess, time, tempfile, sys
from pathlib import Path
here=Path(__file__).resolve().parent
def trial(n,c,z,mib,rate,delay):
    with tempfile.TemporaryDirectory() as root:
        env=dict(os.environ,STRIPES=str(n),C=str(c),ZIP=str(z),MIB=str(mib),INPUT=str(here/'rows.bin'),GOMAXPROCS="4")
        with subprocess.Popen([here/'link',str(rate),str(delay)],stdin=subprocess.PIPE,cwd=root,env=env) as server:
            for k in range(500):
                if (Path(root)/'endpoint').exists(): break
                if server.poll() is not None: raise RuntimeError('endpoint failed')
                time.sleep(.01)
            r=subprocess.run([here/os.environ['VARIANT'],'-test.run','^TestUploadLink$','-test.timeout','90s'],cwd=root,env=env,stdout=subprocess.PIPE,text=True)
            server.stdin.close()
            if r.returncode:
                print(r.stdout[:1500],file=sys.stderr)
                raise RuntimeError(r.returncode)
            return next(x for x in r.stdout.splitlines() if x.startswith("RESULT,")).split(',',1)[1]

if __name__=="__main__":
    cases=[(1,0,128,1000,30),(4,0,256,5000,50),(16,0,480,1000,10),(16,1,1600,1000,10)]
    vs=sys.argv[1:] or ['stock','lazy']
    print('trial,variant,mbps,ms,stripes,concurrency,compressed,input_mib,encoded,peak_per_file,parts,peak_rss,micros',flush=True)
    for i in range(int(os.environ.get('REPEATS','3'))):
        for n,z,mib,rate,delay in cases:
            for v in vs[i%len(vs):]+vs[:i%len(vs)]:
                os.environ['VARIANT']='client-'+v
                print(i+1,v,rate,delay,trial(n,0,z,mib,rate,delay),sep=',',flush=True)
