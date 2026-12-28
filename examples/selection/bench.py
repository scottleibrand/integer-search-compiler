"""Run PYTHONPATH=. python3 -B examples/selection/bench.py from the checkout."""
from itertools import permutations
from random import Random
from statistics import median
from time import perf_counter_ns
import platform

from finite import compile_search, BudgetError
from selection import Item, compile_selection
from selection.sparse import SparseSelection
from selection.paths import tune


def timed(f, runs=21):
    times = []
    for _ in range(runs):
        start = perf_counter_ns()
        answer = f()
        times.append((perf_counter_ns()-start)/1e6)
    return round(median(times),4),answer


def before(n,k):
    pub = 'AAABCBCCDDEE'
    values = tuple(90-5*i for i in range(n))
    def valid(x):
        return (all(x[i] != x[j] for i in range(k) for j in range(i))
                and all(pub[x[i]] != pub[x[i+1]] for i in range(k-1))
                and (x[0] == 2 or x[1] == 2 or x[2] == 2))
    def score(x):
        return sum((k-i)*values[x[i]] for i in range(k))
    plan = compile_search([range(n)]*k,where=valid,score=score)
    answer = plan.maximum()
    return answer.value,plan.explain()['joined_cells']


def old_order(items,k):
    """ReaderQueue build 249, after scoring and story filtering, no pins."""
    order = sorted(items,key=lambda x:-x.score)
    for i,p in enumerate((3,8,13,18)):
        if p >= len(order) or sum(x.preferred for x in order[:p]) > i:
            continue
        index = next((j for j in range(p,len(order)) if order[j].preferred),None)
        if index is None:
            break
        order.insert(p-1,order.pop(index))
    for i in range(1,k):
        if order[i].group == order[i-1].group:
            j = next((j for j in range(i+1,len(order)) if order[i].group != order[j].group),None)
            if j is not None:
                order.insert(i,order.pop(j))
    return tuple(x.id for x in order[:k])


def targets(k):
    return {p:i for i,p in enumerate((3,8,13,18),1) if p<=k}


def fixture(n):
    return [Item(str(i),1000-5*i,str(0 if i<3 else i%11),i%5==2,i<2) for i in range(n)]


def small(n,k):
    items = [Item(str(i),90-5*i,g,i==2) for i,g in enumerate('AAABCBCCDDEE'[:n])]
    def run():
        return compile_selection(items,k,quotas={3:1},hard_spacing=True,hard_quotas=True).maximum()
    ms,a = timed(run)
    assert a.complete
    if n==8:
        plan = compile_selection(items,k,quotas={3:1},hard_spacing=True,hard_quotas=True)
        values = [v[0] for x in permutations([r.id for r in items],k) if (v:=plan.evaluate(x))]
        assert max(values)==a.value and len(values)==704
        print('old order', old_order(items,k),'new order',a.witness)
    try:
        slow,(value,cells) = timed(lambda:before(n,k),3)
        assert value==a.value[-1]
    except BudgetError as error:
        slow,cells='budget',str(error)
    print(n,k,'finite ms',slow,'cells',cells,'native ms',ms,'nodes',a.nodes,'optimum',a.value[-1])


def ordered(n,k):
    rows = fixture(n)
    def run():
        return compile_selection(rows,k,quotas=targets(k)).maximum(nodes=50000)
    ms,a = timed(run)
    legacy,old = timed(lambda:old_order(rows,k))
    before_value = compile_selection(rows,k,quotas=targets(k)).evaluate(old)[0]
    assert a.complete and a.value>=before_value
    print(n,k,'greedy ms',legacy,'objective',before_value,'native ms',ms,'objective',a.value,'nodes',a.nodes)


def edits():
    rows = fixture(100)
    plan = compile_selection(rows,20,quotas=targets(20))
    first = plan.maximum()
    def edit():
        plan = compile_selection(rows,20,quotas=targets(20))
        plan.maximum()
        plan.remove('0')
        plan.add([Item(str(i),500-i,str(i%11)) for i in range(100,105)])
        plan.update_scores({str(i):950-i for i in range(10,20)})
        plan.freeze(first.witness[1:4])
        return plan
    def run(reuse):
        samples = []
        for _ in range(21):
            plan = edit()
            start = perf_counter_ns()
            a = plan.maximum(incremental=reuse,nodes=50000)
            samples.append((perf_counter_ns()-start)/1e6)
        return round(median(samples),4),a
    warm,a = run(True)
    cold,b = run(False)
    assert a.complete and b.complete and a.witness==b.witness
    print('edited 104/20 warm ms',warm,'cold ms',cold,'nodes',a.nodes,b.nodes)
    def lower():
        plan.update_scores({'99':plan_score.pop()})
        return plan.maximum()
    plan_score = list(range(200,221))
    ms,c = timed(lower)
    assert c.nodes==0 and c.witness==first.witness
    print('lower unused score + solve ms',ms,'nodes',c.nodes)


def random_cases(seed):
    rng = Random(844)
    counts = [0]*4
    samples = []
    for _ in range(50):
        rows = [Item(str(i),1000-i*5,str(rng.randrange(8)),rng.random()<.17,i<3) for i in range(100)]
        plan = compile_selection(rows,20,quotas=targets(20))
        order = old_order(rows,20)
        legacy = plan.evaluate(order)[0]
        start = perf_counter_ns()
        if seed:
            plan.propose(order)
        a = plan.maximum(nodes=20000)
        samples.append((perf_counter_ns()-start)/1e6)
        counts[0]+=a.complete
        counts[1+(a.value==legacy)+2*(a.value<legacy)]+=1
    if seed:
        assert counts[-1] == 0
    print('random 100/20 seeded',seed,'complete,better,equal,worse',counts,'median ms',round(median(samples),4))


def sparse():
    scores = {str(i):1000-5*i for i in range(100)}
    edges = {(str(i),str(i+1)):200 for i in range(100) if i%5!=4}
    def run():
        return SparseSelection(20).maximum(scores,edges)
    ms,(value,ids) = timed(run)
    assert len(ids)==20 and value==sum(scores[i] for i in ids)-sum(
        cost for (i,j),cost in edges.items() if i in ids and j in ids)
    session = SparseSelection(20)
    session.maximum(scores,edges)
    def change():
        scores['0']+=1
        return session.maximum(scores,edges)
    update,answer = timed(change)
    assert answer==run()
    print('sparse 100/20 cold ms',ms,'edit ms',update,'stats',session.stats,'initial optimum',value)


def replay():
    rng = Random(80)
    days = [[(rng.randrange(-10,11),rng.randrange(1000)) for _ in range(20)] for _ in range(30)]
    def metric(i,order):
        return sum((5-j)*int(days[i][x][1]+days[i][x][0]*43>850) for j,x in enumerate(order))
    def brute():
        def score(x):
            return sum(metric(i,sorted(range(20),key=lambda j:-lines[j][0]*x-lines[j][1])[:5])
                       for i,lines in enumerate(days[:20]))
        return max(((x,score(x)) for x in range(1001)),key=lambda p:p[1])
    exact,result = timed(lambda:tune(days[:20],5,0,1001,metric))
    slow,expected = timed(brute,3)
    assert expected==result[:2]
    x = result[0]
    held = sum(metric(i,sorted(range(20),key=lambda j:-lines[j][0]*x-lines[j][1])[:5])
               for i,lines in enumerate(days[20:],20))
    print('synthetic policy brute ms',slow,'paths ms',exact,'parameter,train,segments',result,'holdout',held)


if __name__=='__main__':
    print(platform.system(),platform.release(),platform.machine(),platform.python_version())
    print('first solve including host compiler ms',timed(lambda:compile_selection(fixture(8),5).maximum(),1)[0])
    for args in [(8,5),(12,5),(12,6)]:
        small(*args)
    ordered(30,10)
    ordered(100,20)
    edits()
    random_cases(False)
    random_cases(True)
    sparse()
    replay()
