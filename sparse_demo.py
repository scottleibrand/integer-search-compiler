"""Native elimination of 96 decisions, without listing their joint assignments."""
from finite import compile_search
from time import perf_counter

def score(x):
    return sum(abs(x[i]-x[i+1]) for i in range(95))

def valid(x):
    return all(x[i]!=x[i+1] for i in range(95))

if __name__=='__main__':
    t=perf_counter()
    plan=compile_search([range(3)]*96,score=score,where=valid)
    with plan.native() as run:
        print(run.method,run.cache_info['status'],'build or load ms',1000*(perf_counter()-t))
        low=run.minimum()
        print('min',low.value,low.count,run.stats)
        assert (low.value,low.count,low.witness)==(95,2**49,(0,1)*48)
        assert run.stats['joined_cells']==858
        assert run.count()==3*2**95 and run.first()==(0,1)*48
        high=run.maximum()
        assert (high.value,high.count,high.witness)==(190,2,(0,2)*48)
        print('feasible',run.count(),'max',high.value,high.count)
