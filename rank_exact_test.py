"""Replay the compiled-source interface and compare periodic counts to independent counts."""
import itertools
import math
import subprocess

import isc
from finite import count_box_le


def main():
    cases = []
    for m in range(5):
        jobs, values = [], []
        for n in range(6):
            us = [sum(t)-m*(m-1)//2 for t in itertools.combinations(range(n+m),m)]
            for k in range(m*n+2):
                jobs.append((n,k))
                values.append(sum(u <= k for u in us))
        cases.append((m,jobs,values))
    for m in range(5,10):
        jobs = [(10**9,k) for k in (1, 33095, 1_947_336_735, m*10**9-1, m*10**9)]
        values = [count_box_le(m,n,k) for n,k in jobs]
        assert values[-1] == math.comb(10**9+m,m)
        cases.append((m,jobs,values))
    program = isc.technique('certified_ranks')()
    for m,jobs,values in cases:
        program += f'#guard RankExact.counts {m} {jobs} == some {values}\n'
    program += """
#guard RankExact.counts 10 [(12,24)] == none
#guard RankExact.cutoffs 2 [(3,0),(3,2)] == [0,2]
#guard RankExact.cutoffs 10 [(2,0),(2,1)] == [0,1]
#guard RankExact.intervals [1,2] [[4,5,6,7]] 15 == [some (-6,-2)]
#guard RankExact.intervals [-1,0] [[2,3,4,5]] 15 == [some (-6,-2)]
#guard RankExact.intervals [1,2,3] [[4,5,6]] 40 == [none]
"""
    subprocess.run(['lean','-j2','-DwarningAsError=true','--stdin'],
                   input=program, text=True, check=True)


if __name__ == '__main__':
    main()
