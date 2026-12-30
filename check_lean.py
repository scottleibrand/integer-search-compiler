"""Rebuild checked models and run generated certificates in a temporary Lean path."""
from pathlib import Path
import argparse
import os
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
STD = ['kernels/Family','kernels/Bounds','finite/Coverage','finite/Incremental','finite/Grid','finite/Batch','finite/Scatter','finite/Optimum',
       'finite/Elimination','finite/Dependencies','finite/Grouping','finite/Packed','finite/Ranges','finite/Cnf',
       'loops/Reciprocal','loops/Variable','finite/Pairs','finite/RankTail','finite/Word','finite/Weighted','isc/Statistics','isc/Sweep','isc/Multisets','isc/Joint','isc/Bridge','pilot/Carry',
       'isc/Emit','isc/Runtime','placement/Components','placement/isc_placement/Bounds','placement/isc_placement/Packing',
       'placement/isc_placement/Placement']
# Files that continue another one. Certificates paste them together the same way.
SEARCH = ['placement/isc_placement/'+n for n in ('Placement','Snapshot','Refute','Cover')]
JOINED = [(*SEARCH,'placement/isc_placement/'+n) for n in ('Optimal','Fewest')] + [(*SEARCH,'placement/isc_placement/Optimal','placement/isc_placement/Detour')] + [(*SEARCH[:2],'placement/isc_placement/'+n) for n in ('Nights','Failure','Balance')]


def runner(lean, env):
    def run(path, out=None, reject=False):
        args = [lean,'-j2','-M','2304','-DwarningAsError=true',path]
        if out:
            out.parent.mkdir(exist_ok=True,parents=True)
            args.extend(['-o',out])
        p = subprocess.run(args,env=env,cwd=ROOT,capture_output=True,text=True)
        msg = p.stdout+p.stderr
        if reject:
            if not p.returncode or 'decide' not in msg or 'false' not in msg:
                raise AssertionError('expected rejected certificate: '+msg[:800])
            print('Rejected deliberately invalid',path.name,flush=True)
            return
        if p.returncode or 'sorryAx' in msg or 'Lean.ofReduceBool' in msg:
            raise RuntimeError(f'Lean failed: {path}\n{msg[-2000:]}')
        print(msg[:1600],end='',flush=True)
    return run


def mathlib_paths(mathlib):
    if not mathlib:
        return []
    m=Path(mathlib).resolve()
    return [str(m/'.lake/build/lib/lean'),*map(str,(m/'.lake/packages').glob('*/.lake/build/lib/lean'))]


def verify(plan, *, lean, mathlib=None, **options):
    """Run all certificates on a trusted plan, raising on any failed file."""
    with TemporaryDirectory() as td:
        env = {**os.environ,'LEAN_PATH':os.pathsep.join(mathlib_paths(mathlib))}
        run = runner(Path(lean).resolve(),env)
        certs = plan.certificates(**options) if hasattr(plan,'certificates') else [plan.certificate(**options)]
        count = 0
        for count,code in enumerate(certs,1):
            path = Path(td)/f'Proof{count}.lean'
            path.write_text(code)
            run(path)
        if not count:
            raise ValueError('no certificate')
        return count


def check(lean, mathlib=None, tests=False, repo=None):
    lean = Path(lean).resolve()
    with TemporaryDirectory() as td:
        tmp = Path(td)
        paths = [str(tmp),*mathlib_paths(mathlib)]
        env = {**os.environ,'LEAN_PATH':os.pathsep.join(paths),'ISC_CACHE_DIR':str(tmp/'cache')}
        run = runner(lean, env)
        for name in STD+(['Parametric','Products','Likelihood','Projection','loops/Scan','finite/Period'] if mathlib else []):
            print('Checking',name,flush=True)
            run(name+'.lean',tmp/(name+'.olean'))
        for names in JOINED:
            print('Checking',' + '.join(names),flush=True)
            path = tmp/'Joined.lean'
            path.write_text(''.join((ROOT/(n+'.lean')).read_text() for n in names))
            run(path)
        if not mathlib:
            print('Mathlib checks skipped. Supply --mathlib to include them.')
        if tests or repo:
            original = os.environ.get("ISC_CACHE_DIR")
            os.environ['ISC_CACHE_DIR'] = str(tmp/'cache')
            try:
                sources = []
                if tests:
                    sources.append(examples(mathlib))
                if repo:
                    sources.append(workloads(repo,tmp,mathlib))
                for stream in sources:
                    for name,code,bad in stream:
                        print('Checking emitted',name,len(code),'bytes',flush=True)
                        path = tmp/(name+'.lean')
                        path.write_text(code)
                        run(path,reject=bad)
            finally:
                if original is None:
                    del os.environ['ISC_CACHE_DIR']
                else:
                    os.environ['ISC_CACHE_DIR'] = original
    print('Lean checks passed',flush=True)


def examples(mathlib):
    from finite import compile_search,compile_batch
    if mathlib:
        from loops.lowering import parse
        from views import Program
        from products import ProductProgram
        from equal_shares import EqualShares
        from parametric import Segment
        profile = EqualShares(3,{'A':3,'B':2},{'A':[0,1],'B':[1,2]})
        first = next(profile.paths(0,12,record=True))
        yield 'Prices',first.certificate(),False
        yield 'BadPrice',Segment(first.lo,12,first.output,first.guards).certificate(),True
        powers = ProductProgram('x**n-y**n')(x=10**12+1, y=10**12, n=10**12)
        yield 'Products',powers.certificate(),False
        yield 'BadPower',powers.certificate().replace('total negativeTerms < total positiveTerms',
            'total positiveTerms < total negativeTerms'),True
        cut = ProductProgram('(501/500)**k*(499/500)**(n-k)-1').search('k',0,832498446,n=832498445)
        for i,proof in enumerate(cut.certificates()):
            yield f'Cutoff{i}',proof,False
        yield 'ExactTie',ProductProgram('9**500-3**1000')().certificate(),False
        text = (ROOT/'loops/search.py').read_text()
        scan = parse(text).plan([3,5,7,11,257,263])
        yield 'Scan',scan.certificate(),False
        # Flip a live lookup bit rather than just changing proof text.
        scan.lookup[0] ^= 1
        yield 'BadLookup',scan.certificate(),True
        scan.lookup[0] ^= 1
        yield 'Period',scan.period_certificate(),False
        wide = parse(text.replace('2*x + 1','255*x + 1')).plan([5,7,257])
        assert not wide.pack_low
        wide.pack_low = True
        yield 'BadPackedBound',wide.certificate(),True
        yield 'Scalar',Program([('vp','x**5*y',2,32),('mod','(x+1)//7',17),
                               ('vp','x+y',3,4),('exact','abs(y)+(x & 13)')]).certificate(),False
    import sys
    from inspect import getsource
    sys.path.insert(0,str(ROOT/'kernels'))
    from family_test import choose
    from compiler import Grid
    from bounds import certify
    f = certify(getsource(choose),Grid(3,30,11,6),[(0,100)]*30)
    yield 'Recurrence',f.certificate(),False
    yield 'BadHistory',f.certificate().replace('reads 30 1 2','reads 30 1 1'),True
    def score(x):
        return sum(abs(x[i]-x[i+1]) for i in range(95))
    chain = compile_search([range(3)]*96,score=score)
    with chain.native(method='sparse') as s:
        yield 'Chain',s.certificate(),False
    def pair(x):
        return (x[0]+x[1])%2
    p = compile_search([range(5),range(3)],score=pair)
    code = p.certificate()
    yield 'Projected',code,False
    yield 'BadRank',code.replace('⟨0, 3, [2, 4]⟩','⟨0, 2, [2, 4]⟩'),True
    yield 'BadStep',code.replace('(4096, [0, 1]), ', '',1),True
    with p.native(method='dense',device='cpu') as s:
        yield 'NativeClasses',s.certificate(),False
    def gate(x):
        return x[1]==1
    q = compile_search(p.domains,score=pair,where=gate)
    collection = compile_batch([p,q],method='shared')
    code = collection.certificate()
    yield 'Shared',code,False
    yield 'BadScope',code.replace('[1], [1]⟩','[1], []⟩'),True
    collection.groups[0][1].choices[1] = ((1,-1),)
    yield 'BadCorrection',collection.certificate(),True
    def cap(x):
        return sum(x[i] for i in range(4)) <= 3
    yield 'Inequality',compile_search([range(4)]*4,where=cap).certificate(),False
    from isc.joint import joint_range
    code = joint_range(3,{0:20,3:7,6:4}).certificate()
    yield 'JointRange',code,False
    yield 'BadJointRange',code.replace('q ≤ 4','q ≤ 5'),True


def workloads(repo,tmp,mathlib):
    from array import array
    from bench_incremental import fixtures, pinned_radar, radar
    from finite import compile_batch
    import families
    from loops.lowering import parse,prime
    if mathlib:
        ps = [i for i in range(5,1601) if prime(i)]
        scan = parse((ROOT/'loops/search.py').read_text()).plan(ps)
        yield 'FullScan',scan.certificate(),False
        yield 'FullPeriod',scan.period_certificate(),False
    data=tmp/'data'
    fixtures.extract(repo.resolve(),data)
    for job in fixtures.fixture(data,data):
        name=job[0]
        a=array('I',(data/name/'data.bin').read_bytes())
        family=families.compile_job(job,a)
        for i,code in enumerate(family.certificates()):
            yield f'Bounds_{name}_{i}',code,False
    for kind in (0,1,2):
        if kind<2:
            plan,edits,answers,_=pinned_radar(data,kind,2)
        else:
            plan,edits,answers=radar(data,2)
        plans=[plan]
        for edit in edits:
            plans.append(plans[-1].with_scores(edit))
        batch=compile_batch(plans,workers=2)
        if batch.minimum()!=tuple(answers):
            raise AssertionError('radar answer mismatch')
        yield f'RadarBatch{kind}',batch.certificate(),False
        if kind==1:
            with plan.native(device='cpu',method='dense') as session:
                if session.minimum()!=answers[0]:
                    raise AssertionError('radar grouping mismatch')
                yield 'RadarGroups',session.certificate(),False
    yield from fallback_examples(data)


def fallback_examples(data):
    from bench_incremental import feedback, aachen
    from finite import compile_batch
    for name,fixture,option in [('Feedback4',feedback,4),('Feedback5',feedback,5),
                                ('AachenCode',aachen,'code'),('AachenTable',aachen,'table')]:
        plan,edits,answers = fixture(data,option)
        plans = [plan]
        for edit in edits:
            plans.append(plans[-1].with_scores(edit))
        batch = compile_batch(plans,workers=2)
        if batch.minimum()!=tuple(answers):
            raise AssertionError(name+' answer mismatch')
        for i,code in enumerate(batch.certificates()):
            yield f'{name}_{i}',code,False


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',required=True,type=Path)
    p.add_argument('--mathlib',type=Path)
    p.add_argument('--examples',action='store_true')
    p.add_argument('--repo',type=Path,help='also check the pinned public research fixtures')
    args=p.parse_args()
    check(args.lean,args.mathlib,args.examples,args.repo)
