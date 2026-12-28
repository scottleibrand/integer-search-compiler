"""No data checkout needed. Run with python3 -B finite_demo.py."""
from finite import compile_search
from views import Factored


def path(length=96):
    def score(x):
        return sum(abs(x[i]-x[i+1]) for i in range(length-1))

    def valid(x):
        return all(x[i] != x[i+1] for i in range(length-1))

    plan = compile_search([range(3)]*length, score=score, where=valid)
    low = plan.minimum()
    stats = plan.explain()
    assert low.value == length-1 and valid(low.witness)
    assert score(low.witness) == low.value
    assert plan.count() == 3*2**(length-1)
    print('Path:', 3**length, 'candidates,', stats['joined_cells'], 'join cells, minimum',
          low.value, 'attained', low.count, 'times')


def powers():
    def ok(x):
        return (x[0]**3*x[1]) % 81 == 0 and (x[0]+x[1]) % 7 != 0

    a = [Factored({2: 10**9, 3: k}) for k in range(3)]
    b = [Factored({3: k}) for k in range(5)]
    query = compile_search([a,b], where=ok)
    print('Prime powers:', query.count(), 'solutions using', query.explain()['representations'])


if __name__ == '__main__':
    path()
    powers()
