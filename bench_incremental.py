"""Replay local-table updates from the pinned squarefree, Aachen and radar data."""
from collections import defaultdict
from contextlib import ExitStack
from itertools import product
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
from time import perf_counter_ns
import argparse
import json
import platform
import runpy

from finite import Answer, compile_search, compile_batch
from bench_native import controls, fixtures


def optimal(rows):
    best, ways, first = None, 0, None
    for score,x in rows:
        if not ways or score<best:
            best,ways,first=score,1,x
        elif score==best:
            ways+=1
    return Answer(best,ways,first)


def feedback(data, labels):
    # Use the original verifier to extract the two failed labels and available
    # third choices for every witness. Preserve first appearance of each phase.
    path=data/'feedback/lower.py'
    head,sep,_=path.read_text().partition('    # Every shared alphabet')
    assert sep
    env={'__file__':str(path),'__name__':'witness_extraction'}
    exec(compile(head+'    return shared\n',str(path),'exec'),env)
    groups=defaultdict(list)
    for phase,a,b,mask in env['checks']():
        groups[phase].append((a,b,mask))
    assert len(groups)==19 and sum(map(len,groups.values()))==280
    full=(1<<31)-1
    domains=[range(labels)]*7
    encoders=list(product(*domains))
    losses=[0]*len(encoders)
    edits,answers,scopes=[],[Answer(0,len(encoders),encoders[0])],[]
    initial={}
    for phase,group in groups.items():
        axes=sorted({j for a,b,_ in group for j in (a,b)})
        assert len(axes)<=5
        padded=axes+[axes[0]]*(5-len(axes))
        scopes.append((phase,*padded))
        patch={}
        for values in product(range(labels),repeat=len(axes)):
            row=dict(zip(axes,values))
            forbidden=defaultdict(int)
            for a,b,mask in group:
                forbidden[row[a],row[b]] |= full^mask
            key=(phase,*(row[i] for i in padded))
            initial[key]=0
            if full in forbidden.values():
                patch[key]=1
        edits.append(patch)
        # Independent direct intersections on every full encoder. No local
        # tables or partial assignments are used by the reference calculation.
        for k,x in enumerate(encoders):
            allowed={}
            for a,b,mask in group:
                key=x[a],x[b]
                allowed[key]=allowed.get(key,full)&mask
                if not allowed[key]:
                    losses[k]+=1
                    break
        answers.append(optimal(zip(losses,encoders)))
    def score(x):
        return sum(initial[p,x[a],x[b],x[c],x[d],x[e]] for p,a,b,c,d,e in scopes)
    assert (answers[-1].value==0)==(labels>=5)
    return compile_search(domains,score=score,score_table=initial),edits,answers


def aachen(data,family):
    # Published windows, in file order. Each query finds the maximum compulsory
    # work among timetables satisfying the two local policies, before screening.
    source=data/'aachen/retiming'
    m=runpy.run_path(str(source/'screen.py'))
    lines=m['MODEL']['LINES'][family]
    domains=[m['GRID']]*len(lines)
    ids={row[0]:i for i,row in enumerate(lines)}
    arcs=[]
    for u,v in [('14','24'),('16','24'),('24','14')]:
        i,j=ids[u],ids[v]
        arcs.append((i,j,lines[j][1]-lines[i][1]-lines[i][4],lines[j][3]))
    def allowed(x):
        return (all(5<=(t+x[j]-x[i])%h<=15 for i,j,t,h in arcs)
                and all(abs(2*x[i])<=line[3] for i,line in enumerate(lines)))
    feasible=[x for x in product(*domains) if allowed(x)]
    assert len(feasible)==3645
    edits,answers=[],[]
    for window in json.loads((source/'windows.json').read_text())[family]:
        costs,_=m['prices'](family,*window)
        frame={(i,t):-v for i,table in enumerate(costs) for t,v in table.items()}
        if not answers:
            initial=frame.copy()
        else:
            edits.append({k:v for k,v in frame.items() if previous[k]!=v})
        previous=frame
        answers.append(optimal((-sum(c[t] for c,t in zip(costs,x)),x) for x in feasible))
    def score(x):
        return sum(initial[i,x[i]] for i in range(len(lines)))
    return compile_search(domains,score=score,score_table=initial,where=allowed),edits,answers


def pinned_radar(data, bit, workers):
    # Query the best completion for every allowed choice of one row. The
    # penalty exceeds the entire range of the unmodified objective.
    mod=runpy.run_path(str(data/'radar/triangle/verify.py'))
    _,initial=mod['table']()
    pairs=mod['pairs']
    domains=[[w for w in range(32) if mod['valid'](w) and (w>>i)&1==bit] for i in range(5)]
    onepass=controls(domains,pairs,initial,workers,pins=True)
    penalty=1+len(pairs)*(max(initial.values())-min(initial.values()))
    # Reference: score each original assignment once, updating all five bins.
    minima={}
    for x in product(*domains):
        v=sum(initial[i,j,x[j],x[i]] for i,j in pairs)
        for key in enumerate(x):
            prev=minima.get(key)
            if prev is None or v<prev[0]:
                minima[key]=[v,1,x]
            elif v==prev[0]:
                prev[1]+=1
    for i,d in enumerate(domains):
        for w in d:
            initial[i,w]=0
    def score(x):
        return (sum(initial[i,j,x[j],x[i]] for i,j in pairs)
                + sum(initial[i,x[i]] for i in range(5)))
    edits=[]
    bins=[a for (i,_),a in minima.items() if i==0]
    best=min(v for v,n,x in bins)
    answers=[Answer(best,sum(n for v,n,x in bins if v==best),
                    min(x for v,n,x in bins if v==best))]
    assert (answers[0].value,answers[0].count)==[(0,3277),(0,164966)][bit]
    previous={}
    for i,d in enumerate(domains):
        for w in d:
            current={(i,u):penalty for u in d if u!=w}
            edits.append({k:current.get(k,0) for k in current.keys()|previous.keys()
                          if previous.get(k,0)!=current.get(k,0)})
            previous=current
            answers.append(Answer(*minima[i,w]))
    print('row choices with a zero-cost completion',sum(a.value==0 for a in answers[1:]),'of',len(edits))
    return compile_search(domains,score=score,score_table=initial),edits,answers,onepass


def radar(data,workers):
    # Sensitivity experiment. Remove and restore the published nonzero charges
    # of one pair at a time. The original case has a complete dependency graph.
    mod=runpy.run_path(str(data/'radar/triangle/verify.py'))
    _,initial=mod['table']()
    pairs=mod['pairs']
    domains=[[w for w in range(32) if mod['valid'](w) and (w>>i)&1] for i in range(5)]
    ref,write=controls(domains,pairs,initial,workers)
    answers=[ref['hand']()]
    assert answers[0]==Answer(0,164966,(1,2,5,9,17))
    edits=[]
    for a,b in pairs:
        entries={(a,b,v,u):initial[a,b,v,u] for u in domains[a] for v in domains[b] if initial[a,b,v,u]}
        assert entries
        for patch in (dict.fromkeys(entries,0),entries):
            for key,value in patch.items():
                write(key,value)
            edits.append(patch)
            answers.append(ref['hand']())
    def score(x):
        return sum(initial[i,j,x[j],x[i]] for i,j in pairs)
    return compile_search(domains,score=score,score_table=initial),edits,answers


def run(name,plan,edits,answers,onepass=None,*,directory,args):
    print('workload',name,'assignments',plan.candidates,'frames',len(answers),
          'changed_answers',sum(a!=b for a,b in zip(answers,answers[1:])),
          'edited_keys',sum(map(len,edits)), 'last',answers[-1],flush=True)
    assert len(edits)+1==len(answers)
    with ExitStack() as stack:
        variants={}
        for label in ('full','incremental','dense'):
            variants[label]=stack.enter_context(plan.native(method='dense' if label=='dense' else 'sparse',
                                                           device='cpu',cache=directory,workers=args.workers))
        if onepass:
            variants["onepass"]=onepass
        if args.batch:
            start=perf_counter_ns()
            plans=[plan]
            for patch in edits:
                plans.append(plans[-1].with_scores(patch))
            snapshots=perf_counter_ns()
            batch=compile_batch(plans,workers=args.workers,cache=directory)
            end=perf_counter_ns()
            print('batch',batch.stats,'snapshots_ms',(snapshots-start)/1e6,'build_ms',(end-snapshots)/1e6,flush=True)
            assert batch.minimum()==tuple(answers)
            if all(g['method']=='shared' for g in batch.stats):
                variants['compiled']=batch.minimum
                if args.certificates:
                    args.certificates.mkdir(exist_ok=True,parents=True)
                    (args.certificates/(name+'.lean')).write_text(batch.certificate())
        times={label:[] for label in variants}
        labels=list(variants)
        for trial in range(-1,args.rounds):
            for j in range(len(labels)):
                label=labels[(trial+1+j)%len(labels)]
                session=variants[label]
                reuse=label=='incremental'
                if label in ('onepass','compiled'):
                    t=perf_counter_ns()
                    results=session()
                else:
                    session.bind(plan)
                    # Clear prior messages without altering the initial input.
                    session.minimum(incremental=False)
                    results=[]
                    stats=[]
                    t=perf_counter_ns()
                    results.append(session.minimum(incremental=reuse))
                    for patch in edits:
                        session.update_scores(patch)
                        results.append(session.minimum(incremental=reuse))
                        if trial<0:
                            stats.append(session.stats)
                elapsed=(perf_counter_ns()-t)/1e6
                for index,(got,expected) in enumerate(zip(results,answers,strict=True)):
                    assert got==expected,(label,index,got,expected)
                if trial<0 and reuse:
                    joined=sum(s['joined_cells'] for s in stats)
                    actual=sum(s['recomputed_cells'] for s in stats)
                    rebuilt=sum(s['recomputed_tables'] for s in stats)
                    reused=sum(s['reused_tables'] for s in stats)
                    print('after_first full_join_cells',joined,'actual',actual,'reused_tables',
                          reused,'of',reused+rebuilt,'skipped_fraction',round(1-actual/joined,5))
                if trial>=0:
                    times[label].append(elapsed)
        for label,values in times.items():
            print(label,'median_ms',round(median(values),5),'samples',*(round(v,5) for v in values))
        print('full/incremental',round(median(times['full'])/median(times['incremental']),4),
              'dense/incremental',round(median(times['dense'])/median(times['incremental']),4),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',required=True,type=Path)
    ap.add_argument('--workers',type=int,default=6)
    ap.add_argument('--rounds',type=int,default=9)
    jobs={'feedback4':lambda d:feedback(d,4),'feedback5':lambda d:feedback(d,5),
          'aachen_code':lambda d:aachen(d,'code'),'aachen_table':lambda d:aachen(d,'table'),
          'radar':lambda d:radar(d,args.workers),
          'pin0':lambda d:pinned_radar(d,0,args.workers),'pin1':lambda d:pinned_radar(d,1,args.workers)}
    ap.add_argument('--batch',action='store_true',help='also compile related queries together')
    ap.add_argument('--certificates',type=Path,help='emit standalone Lean proofs for shared batches')
    ap.add_argument('--only',nargs='+',choices=jobs)
    args=ap.parse_args()
    if args.certificates and not args.batch:
        ap.error('--certificates needs --batch')
    if not 1<=args.workers<=64:
        ap.error('expected 1..64 workers')
    if args.rounds<3:
        ap.error('use three or more rounds')
    print(platform.system(),platform.machine(),platform.python_version(),fixtures.REV,
          args.workers,'workers',args.rounds,'rounds',flush=True)
    with TemporaryDirectory() as td:
        d=Path(td)
        fixtures.extract(args.repo.resolve(),d)
        for name in args.only or jobs:
            run(name,*jobs[name](d),directory=d/'cache',args=args)
