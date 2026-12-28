"""Emit native code and its data from a bounded scan, independently of the benchmark."""
import argparse
from pathlib import Path
from lowering import parse,prime

def emit(src,primes,out):
    plan=parse(src).plan(primes)
    plan.write(out)
    return plan

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument("source",type=Path)
    ap.add_argument("out",type=Path)
    ap.add_argument("--lower",type=int,default=5)
    ap.add_argument("--upper",type=int,default=1600)
    args=ap.parse_args()
    if not (3<=args.lower<=args.upper<=1000000):ap.error('require 3 <= lower <= upper <= 1000000')
    spec=parse(args.source.read_text())
    if spec.selection in ("groups","group_prefix"):
        ap.error("use the root emit.py with --prime-groups FILE for a grouped scan")
    p=emit(args.source.read_text(),[i for i in range(args.lower,args.upper+1) if prime(i)],args.out)
    print(p.spec)
    if spec.selection=='fixed':
        print(len(p.rows),'moduli,',p.split,'table lookups,',len(p.lookup),'cells')
    else:
        print('variable CPU scan',spec.selection)
