"""Generate native code or a period histogram from one selected function. Input is parsed, never imported."""
import argparse,ast,json,sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base/'kernels'))
from compiler import Grid,emit_source
sys.path.insert(0,str(base/'loops'))
from lowering import parse,prime

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--function')
    parser.add_argument('--lean',type=Path,help='require successful Lean plan checks before emission')
    parser.add_argument('--mathlib',type=Path,help='prebuilt Mathlib tree for checked scans')
    parser.add_argument('--bounds', type=Path, help='JSON list of [low, high] pairs, one per word')
    parser.add_argument('--cpu-only', action='store_true', help='compile a family without Metal')
    parser.add_argument('--rows', action='store_true', help='also generate full-history CPU row reuse')
    parser.add_argument('--cases',type=int)
    parser.add_argument('--words',type=int)
    parser.add_argument('--steps',type=int,default=1)
    parser.add_argument('--width',type=int,default=1)
    parser.add_argument('--depth',type=int)
    parser.add_argument('--lower',type=int,default=5)
    parser.add_argument('--window',action='store_true',help='CPU header accepting offsets from a two-word origin')
    parser.add_argument('--prime-groups',type=Path,help='JSON array of ordered prime lists for a grouped scan')
    parser.add_argument('--upper',type=int,default=1600)
    parser.add_argument('--period', action='store_true', help='write an exact full-cycle histogram for a divisibility scan')
    parser.add_argument('--valid', type=lambda s:int(s,0), help='fixed mask for --period (default all shifts)')
    args=parser.parse_args()
    if args.mathlib and not args.lean:
        parser.error('--mathlib requires --lean')
    if args.lean:
        from check_lean import verify
    if args.valid is not None and not args.period:
        parser.error('--valid requires --period')
    if args.rows and not args.bounds:
        parser.error('--rows needs --bounds')
    if args.cpu_only and not args.bounds:
        parser.error('--cpu-only needs --bounds')
    candidates=[f for f in ast.parse(args.source.read_text()).body
                if isinstance(f,ast.FunctionDef) and (not args.function or f.name==args.function)]
    if len(candidates)!=1:parser.error('select exactly one function with --function')
    node=candidates[0]
    src=ast.unparse(node)
    if any(isinstance(x,ast.Yield) for x in ast.walk(node)):
        if args.bounds:parser.error('bounds are for maps and recurrences')
        spec=parse(src)
        grouped=spec.selection in ('groups','group_prefix')
        if grouped != bool(args.prime_groups):
            parser.error('--prime-groups is required exactly for grouped prime scans')
        if args.period and (args.window or spec.selection!='fixed'):
            parser.error('--period requires a fixed prime list without --window')
        if grouped:
            if (args.lower,args.upper)!=(5,1600):parser.error('prime range conflicts with --prime-groups')
            groups=json.loads(args.prime_groups.read_text())
            if not isinstance(groups,list) or not all(isinstance(g,list) for g in groups):
                parser.error('expected an array of arrays of primes')
            plan=spec.plan(groups)
        else:
            if not 3<=args.lower<=args.upper<=1000000:parser.error('invalid prime bounds')
            make=spec.window if args.window else spec.plan
            plan=make([x for x in range(args.lower,args.upper+1) if prime(x)])
        if args.window or spec.selection!='fixed':
            if args.lean:parser.error("no source certificate for variable scans")
            plan.write(args.out)
            print('variable CPU scan',spec.selection,len(plan.groups),'groups')
            return
        if args.lean:
            if not args.mathlib:
                parser.error("checked divisibility scans require --mathlib")
            verify(plan,lean=args.lean,mathlib=args.mathlib,period=args.period,valid=args.valid)
        if args.period:
            from decimal import Decimal
            result = plan.period(args.valid)
            def integer(n):
                return None if n is None else str(Decimal(n))
            report = dict(lower=args.lower, upper=args.upper, moduli=len(plan.qs),
                          valid=plan.spec.mask if args.valid is None else args.valid,
                          scale=plan.spec.scale, bias=plan.spec.bias, shifts=plan.spec.shifts,
                          power=plan.spec.power, need=plan.spec.need,
                          length=integer(result.length), passing=integer(result.passing),
                          counts=list(map(integer,result.counts)),
                          witnesses=list(map(integer,result.witnesses)),
                          peak_states=result.peak_states, exceptional_moduli=result.exceptional_moduli)
            args.out.mkdir(parents=True,exist_ok=True)
            (args.out/'period.json').write_text(json.dumps(report,indent=2)+'\n')
            print('complete period',len(plan.qs),'moduli,',result.peak_states,'peak states')
            return
        plan.write(args.out)
        print('divisibility loop',len(plan.rows),'moduli')
    else:
        if args.period or args.prime_groups or args.window:parser.error('expected a divisibility scan')
        if args.cases is None or args.words is None:parser.error('provide --cases and --words')
        if args.bounds:
            from bounds import certify
            from build_family import build
            if args.depth is not None:
                parser.error('the bounded compiler infers --depth')
            grid=Grid(args.cases,args.words,args.steps,args.width)
            family=certify(src,grid,json.loads(args.bounds.read_text()))
            if args.lean:
                verify(family,lean=args.lean)
            args.out.mkdir(parents=True,exist_ok=True)
            build(family,args.out,args.cpu_only,rows=args.rows)
            print(node.name,family.grid,'groups',len(family.reads),'executable',args.out/'adaptive')
            return
        if args.lean:
            parser.error('checked recurrences need --bounds, including fixed inputs as singleton intervals')
        grid=Grid(args.cases,args.words,args.steps,args.width,args.steps if args.depth is None else args.depth)
        h,m=emit_source(src,grid)
        args.out.mkdir(parents=True,exist_ok=True)
        (args.out/'generated.hpp').write_text(h)
        (args.out/'generated.metal').write_text(m)
        print(node.name,grid,'segmented CPU rows' if 'row_segments' in h else 'scalar cells')
if __name__=='__main__':main()
