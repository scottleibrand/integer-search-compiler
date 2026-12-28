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
    assert low.count == 2**(length//2) + 2**((length+1)//2)
    assert score(low.witness) == low.value
    assert plan.count() == 3*2**(length-1)
    print('Path:', 3**length, 'candidates,', stats['joined_cells'], 'join cells, minimum',
          low.value, 'attained', low.count, 'times')


def residues():
    def distinct(x):
        return all((x[i]-x[j]) % 6 != 0 for i in range(6) for j in range(i))

    query = compile_search([range(60)]*6, where=distinct)
    count = query.count()
    stats = query.explain()
    assert count == 720 * 10**6 and distinct(query.first())
    assert stats['distinct_candidates'] == 6**6
    print('Residues:', query.candidates, 'candidates,', stats['distinct_candidates'],
          'classes,', count, 'solutions')


def powers():
    def ok(x):
        return (x[0]**3*x[1]) % 81 == 0 and (x[0]+x[1]) % 7 != 0

    a = [Factored({2: 10**9, 3: k}) for k in range(3)]
    b = [Factored({3: k}) for k in range(5)]
    query = compile_search([a,b], where=ok)
    assert query.count() == 9
    print('Prime powers:', query.count(), 'solutions using', query.explain()['representations'])


if __name__ == '__main__':
    path()
    residues()
    powers()
