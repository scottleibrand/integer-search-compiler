# What can partial joint counts say about the count of everything at once?

A log was reduced to summary counts: how many rows had property A, how many
had both A and B, and so on. Nobody recorded how many rows had **every**
property. The SDK can often prove the exact set of possible answers from the
counts alone, in one pass and without a solver.

~~~python
from itertools import combinations
import isc

# A million rows, 32 components. Each failed 10,000 times, each pair 100 times.
counts = {0: 1_000_000}
counts.update({1 << i: 10_000 for i in range(32)})
counts.update({1 << i | 1 << j: 100 for i, j in combinations(range(32), 2)})

r = isc.technique('joint_range')(32, counts)
assert r.high == 100         # all 32 failed together 0, 1, ..., or 100 times
w = r.witness(37)            # an archive with these counts and 37 such rows
assert w[(1 << 32)-1] == 37  # {exact pattern: number of rows}
~~~

Each key is a bit mask of properties. Its value is the number of rows having
**at least** those properties. Mask 0 is the number of rows and is required.
Every other proper subset is optional. All values are plain Python integers.
Malformed input raises `ValueError`.

## Read the result carefully

* **A range is exact.** Every integer from 0 through `r.high` is possible and
  no other is. `r.high` is always the smallest supplied count.
* **None is inconclusive.** It does not mean the range is smaller. With ten
  rows and three single counts of five, the test declines although 0 through
  5 are all possible. None is also the answer for contradictory counts. Use an
  integer solver for these cases.
* The range describes archives that fit the counts. It is not a probability
  or a forecast. If you still have the rows, count them directly.

This is an explicit call. `isc scan` does not look for it and nothing is
rewritten or replaced automatically.

## Why two checks are enough

Put q rows in the full pattern and use only measured patterns for the rest.
From the largest pattern to the smallest, the number of rows with exactly
pattern S is its count less the rows already assigned to larger patterns
containing S. That is a + b·q for integers a and b. If it is nonnegative at
q = 0 and at q = `high`, it is nonnegative between them. No complete total can
exceed a supplied count, so the range is exact. Counts for |F| patterns take
O(|F|²) integer operations.

## Proof and tests

[Joint.lean](../../isc/Joint.lean) proves the range in both directions,
including against archives that use unmeasured patterns. To replay one result
with Lean 4.35.0:

~~~python
from check_lean import verify
small = isc.technique('joint_range')(3, {0: 20, 0b011: 7, 0b110: 4})
verify(small, lean='/path/to/lean')
~~~

The replay states the counts and the range, then recomputes the table in the
Lean kernel. It trusts neither the Python arithmetic nor the witness. Its
memory grows with the square of the number of counts. On Linux
x86-64, 28 properties with all pairs (407 counts) took 7 seconds. The 32
property example above (529 counts) exceeds the runner's 2.3 GB limit.
The Python call itself has no such limit.

[The tests](../../joint_test.py) compare every set of measurements on every
archive of three properties and up to five rows with direct enumeration. They
also check that contradictory counts and damaged certificates are rejected.

~~~sh
python3 -B joint_test.py
~~~

## Origin

Adapted from the [reliability example](https://github.com/scottleibrand/squarefree-remainders/tree/1d00497/applications/reliability)
in squarefree-remainders, by the same author. That page discusses related work,
including Calders and Goethals on itemset bounds. This version adds the
statement over bit masks and the replay of concrete counts.
