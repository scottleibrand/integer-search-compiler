"""Stateful differential tests of sparse message reuse."""
from itertools import product
from random import Random
from finite import Answer, BudgetError, compile_search
from native_test import expect


def exact(domains, score, gate, maximize=False):
    best, count, pick = None, 0, None
    for x in product(*domains):
        if not gate(x):
            continue
        val = score(x)
        if count == 0 or (val>best if maximize else val<best):
            best, count, pick = val, 1, x
        elif val == best:
            count += 1
    return Answer(best, count, pick)


def random_changes():
    rng = Random(913)
    domains = [range(3)]*6
    edges = [(0,1),(1,2),(1,3),(4,5)]
    values = {(k,i,j):0 for k in range(4) for i,j in product(range(3),repeat=2)}
    values[99] = 1
    def cost(x):
        return values[99] + sum(values[k,x[i],x[j]] for k,(i,j) in enumerate(edges))
    def valid(x):
        return enabled and x[2]!=forbid and (x[1]+x[4])%3!=mask
    def plan():
        return compile_search(domains,score=cost,where=valid,score_table=values)
    enabled,forbid,mask=True,0,2
    with plan().native(method='sparse') as run, plan().native(method='sparse') as full:
        keys=list(values)
        for t in range(240):
            maxim=(t//40)%2
            merge=(t//80)%2==0
            if t%23==0:
                enabled,forbid,mask=t!=46,rng.randrange(3),rng.randrange(3)
                run.bind(plan())
                full.bind(plan())
            if t%7==0:
                edits={k:rng.randrange(-2,3) for k in rng.sample(keys,10)}
            elif t%11==0:
                edits={k:0 for k in keys}
            elif t%13==0:
                edits={99:t}
            else:
                edits={rng.choice(keys):rng.randrange(-4,5)}
            values.update(edits)
            if t%4:
                run.update_scores(edits)
            else:
                run.bind_scores(values)
            full.bind_scores(values)
            op='maximum' if maxim else 'minimum'
            got=getattr(run,op)(merge=merge)
            fresh=getattr(full,op)(merge=merge,incremental=False)
            assert got==fresh==exact(domains,cost,valid,maxim),(t,got,fresh)
            assert run.stats['joined_cells']==full.stats['recomputed_cells']
            assert getattr(run,op)(merge=merge)==got and run.stats['recomputed_cells']==0
            if t%17==0:
                n=sum(valid(x) for x in product(*domains))
                assert run.count()==n and not run.stats['warm']
                assert run.first()==next((x for x in product(*domains) if valid(x)),None)
                assert run.stats['recomputed_cells']==0
                assert getattr(run,op)(merge=merge)==got and not run.stats['warm']
        expect(KeyError,lambda:run.update_scores({99:-4, 'missing':3}))
        assert getattr(run,op)(merge=merge)==got
        assert run.stats['reused_tables']==6
    print('240 incremental changes matched full native and exhaustive Python')


def propagation():
    # A change affecting only a losing value stops at the first message.
    # Removing a tie or changing the earliest rank must propagate even at cost 0.
    table={(i,j):int(i==2) for i,j in product(range(3),repeat=2)}
    table.update({(9,i,j):(i-j)**2 for i,j in product(range(3),repeat=2)})
    def cost(x):
        return table[x[0],x[1]] + table[9,x[1],x[2]] + table[9,x[2],x[3]]
    d=[range(3)]*4
    with compile_search(d,score=cost,score_table=table).native(method='sparse') as r:
        def check(edits):
            table.update(edits)
            r.update_scores(edits)
            ans=r.minimum(merge=False)
            assert ans==exact(d,cost,lambda x:True)
            return ans
        assert check({}).count==6
        check({(2,0):5})
        assert r.stats['recomputed_tables']==1 and r.stats['changed_tables']==0
        assert check({(1,0):2}).count==5
        assert r.stats['recomputed_tables']==4
        assert check({(1,0):0,(0,0):2}).witness==(0,1,1,1)
        assert r.stats['recomputed_tables']==4
        assert r.minimum(merge=False,incremental=False).count==5
        assert not r.stats['warm'] and r.stats['reused_tables']==0
        check({})
        assert not r.stats['warm']
    print('Propagation stops on unchanged output and continues on tie or rank change')


def unary_predicate():
    # A capped absolute value, as in the Aachen shift policy, is a local
    # filter and can be compiled without the additive-limit solver.
    def allowed(x):
        return all(abs(2*x[i])<=h for i,h in enumerate([3,5]))
    p=compile_search([range(-3,4)]*2,where=allowed)
    with p.native(method='sparse') as r:
        assert r.count()==15 and r.first()==(-1,-2) and r.exists()
        assert r.stats['warm'] and r.stats['recomputed_cells']==0


def limits():
    table={(i,j):0 for i,j in product(range(5),repeat=2)}
    def score(x):
        return table[x[0],x[1]]+table[x[1],x[2]]+table[x[0],x[2]]
    p=compile_search([range(5)]*3,score=score,score_table=table,budget=100)
    with p.native(method='sparse') as r:
        assert r.minimum().count==125
        r.update_scores({(i,i):1 for i in range(5)})
        expect(BudgetError,r.minimum)
        r.bind_scores(table)
        assert r.minimum().count==125 and not r.stats['warm']
    # A constant cost is handled by the final join, even with no variables.
    constants={0:5}
    def constant(x):
        return constants[0]
    with compile_search([],score=constant,score_table=constants).native(method='sparse') as r:
        assert r.minimum()==Answer(5,1,())
        assert r.update_scores({0:-7}).minimum()==Answer(-7,1,())
    print('Cold restart after budget failure and scalar final updates passed')


def threaded():
    data={(i,j):i+j for i,j in product(range(70),repeat=2)}
    data.update({(9,i,j):(i-j)**2 for i,j in product(range(70),repeat=2)})
    def score(x):
        return data[x[0],x[1]] + data[9,x[1],x[2]]
    p=compile_search([range(70)]*3,score=score,score_table=data)
    with p.native(method='sparse',workers=4) as r:
        assert r.minimum()==Answer(0,1,(0,0,0))
        assert r.update_scores({(69,69):139}).minimum()==Answer(0,1,(0,0,0))
        assert r.stats['recomputed_tables']==1
        assert r.update_scores({(69,69):-7}).minimum()==Answer(-7,1,(69,69,69))
        assert r.stats['recomputed_tables']==3
    print('Four-worker comparison and propagation passed')


if __name__=='__main__':
    if not __debug__:
        raise ValueError('requires assertions')
    random_changes()
    propagation()
    unary_predicate()
    limits()
    threaded()
