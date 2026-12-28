"""Seeded exhaustive oracle for the Boolean count backend."""
import random
from itertools import product
from finite.cnf import count

rng = random.Random(283)
for n in range(10):
    for _ in range(100):
        cs = [[rng.choice((-1,1))*rng.randint(1,n)
               for _ in range(rng.randint(1,6))]
              for _ in range(rng.randrange(18))] if n else []
        expected = sum(all(any(x[abs(v)-1] == (v > 0) for v in c) for c in cs)
                       for x in product((False, True), repeat=n))
        assert count(n,cs) == expected, (n,cs)
assert count(0,[[]]) == 0
assert count(200,[[1,-1],[2,2],[-3]]) == 2**198
assert count(6,[[1,2],[-3,4]]) == 36
for n, cs in [(-1,[]),(1,[[0]]),(2,[[-3]]),(1,[[True]]),(1,[[1.0]])]:
    try:
        count(n,cs)
    except ValueError:
        continue
    raise AssertionError((n,cs))
print('1000 oracle comparisons and boundary tests passed')
