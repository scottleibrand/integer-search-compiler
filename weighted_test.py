"""Weighted counts against independent scalar DP and explicit enumeration."""
from itertools import product
from math import comb
from random import Random
from finite import BudgetError, weighted_counts
from finite.weighted import _window


def dp(ws, n):
    row = [1]+[0]*n
    for w in ws:
        for i in range(w,n+1):
            row[i] += row[i-w]
    return row


def check():
    rng = Random(9398)
    for size in range(4):
        for ws in product((1,2,4),repeat=size):
            expected = [0]*12
            for x in product(*(range(12//w+1) for w in ws)):
                total = sum(a*b for a,b in zip(ws,x))
                if total<12:
                    expected[total] += 1
            assert weighted_counts(ws,range(12))==expected
    for _ in range(100):
        ws=tuple(rng.choices(range(1,29),k=rng.randint(1,7)))
        n=rng.randint(1,5000)
        oracle=dp(ws,n)
        queries=[n,n-1,n,0,-1,*[rng.randint(0,n) for _ in range(7)]]
        expected=[oracle[i] if i>=0 else 0 for i in queries]
        for native in [False,True]:
            assert weighted_counts(iter(ws),iter(queries),native=native)==expected
            for end in (0,n):
                row,_=_window(ws,end,native)
                assert [row[j] for j in range(sum(ws))]==[
                    0 if i<0 else oracle[i] for i in range(end-sum(ws)+1,end+1)]
    report={}
    for weights in [(7,11,13,17,19),(37,41,43,47,53)]:
        n=1_000_000
        oracle=dp(weights,n)
        targets=[n,n-1,n-sum(weights),n,0,-1]
        assert weighted_counts(weights,targets,native=True,report=report)==[
            oracle[i] if i>=0 else 0 for i in targets]
        assert report['windows']==2 and report['arithmetic']==['128']
    for digits in (15,16,31,32,65,120):
        n=2**digits-1
        row,width=_window([1]*4,n,True)
        assert row[3]==comb(n+3,3)
        assert width==(64 if digits<16 else 128 if digits<32 else None)
    assert weighted_counts([8,8,8],[8000000,1])==[comb(1000002,2),0]
    assert weighted_counts([7,11],[10**30],native=True)[0]==weighted_counts([7,11],[10**30])[0]
    for params,error in [(([0],[1],1),ValueError), (([-1],[5],100),ValueError),
                         (([5,11],[1_000_000],3),BudgetError)]:
        ws,targets,budget=params
        try:
            weighted_counts(ws,targets,budget=budget)
        except error:
            continue
        raise AssertionError(params)


if __name__=='__main__':
    check()
    print('Weighted enumeration, windows, width transitions and budgets passed')
