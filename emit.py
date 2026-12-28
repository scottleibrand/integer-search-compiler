"""Generate C++ and Metal from one selected function. Input is parsed, never imported."""
import argparse,ast,sys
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
    parser.add_argument('--bounds', type=Path, help='JSON list of [low, high] pairs, one per word')
    parser.add_argument('--cpu-only', action='store_true', help='compile a family without Metal')
    parser.add_argument('--cases',type=int)
    parser.add_argument('--words',type=int)
    parser.add_argument('--steps',type=int,default=1)
    parser.add_argument('--width',type=int,default=1)
    parser.add_argument('--depth',type=int)
    parser.add_argument('--lower',type=int,default=5)
    parser.add_argument('--upper',type=int,default=1600)
    args=parser.parse_args()
    if args.cpu_only and not args.bounds:
        parser.error('--cpu-only needs --bounds')
    candidates=[f for f in ast.parse(args.source.read_text()).body
                if isinstance(f,ast.FunctionDef) and (not args.function or f.name==args.function)]
    if len(candidates)!=1:parser.error('select exactly one function with --function')
    node=candidates[0]
    src=ast.unparse(node)
    if any(isinstance(x,ast.Yield) for x in ast.walk(node)):
        if args.bounds:parser.error('bounds are for maps and recurrences')
        if not 3<=args.lower<=args.upper<=100000:parser.error('invalid prime bounds')
        plan=parse(src).plan([x for x in range(args.lower,args.upper+1) if prime(x)])
        plan.write(args.out)
        print('divisibility loop',len(plan.rows),'moduli')
    else:
        if args.cases is None or args.words is None:parser.error('provide --cases and --words')
        if args.bounds:
            import json
            from bounds import certify
            from build_family import build
            if args.depth is not None:
                parser.error('the bounded compiler infers --depth')
            grid=Grid(args.cases,args.words,args.steps,args.width)
            family=certify(src,grid,json.loads(args.bounds.read_text()))
            args.out.mkdir(parents=True,exist_ok=True)
            build(family,args.out,args.cpu_only)
            print(node.name,family.grid,'groups',len(family.reads),'executable',args.out/'adaptive')
            return
        grid=Grid(args.cases,args.words,args.steps,args.width,args.steps if args.depth is None else args.depth)
        h,m=emit_source(src,grid)
        args.out.mkdir(parents=True,exist_ok=True)
        (args.out/'generated.hpp').write_text(h)
        (args.out/'generated.metal').write_text(m)
        print(node.name,grid,'segmented CPU rows' if 'row_segments' in h else 'scalar cells')
if __name__=='__main__':main()
