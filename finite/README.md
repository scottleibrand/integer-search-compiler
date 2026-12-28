# Compiling a finite search from Python

Write a score and a condition on a tuple. Ask for a count, a witness or an optimum. The planner looks for input distinctions it can discard while still answering that question. It accepts a small, trusted subset of Python.

[Boolean configuration counting and guarded ports](CNF.md)

[Range counts](RANGES.md) · [Related searches](BATCH.md) · [Incremental edits](INCREMENTAL.md) · [Lean certificates](../VERIFICATION.md)

Save this in a file in the repository root. The frontend reads the function source.

~~~python
from finite import compile_search

def valid(x):
    return all(x[i] != x[i+1] for i in range(95))

def score(x):
    return sum(abs(x[i]-x[i+1]) for i in range(95))

plan = compile_search([range(3)]*96, where=valid, score=score)
result = plan.minimum()
print(result.value, result.count, result.witness)
print(plan.explain())
print(plan.count())
~~~

There are 3⁹⁶ assignments. The planner sees that only neighbors interact. Once it fixes the second value, it can replace the first pair by a table of three best costs, tie counts and choices. Repeating this step visits 95 × 9 + 3 = **858 cells** during elimination. The minimum is 95 and 562,949,953,421,312 assignments attain it. As an independent check, a minimum path must alternate between the middle value and either extreme. There are two choices of parity and 48 independent choices of extreme. The count of *all* valid paths is 3 × 2⁹⁵.

Run the [three examples](../finite_demo.py) with `python3 -B finite_demo.py`. They need no packages.

For sparse graphs and cross-process reuse, try [native elimination and caching](LAYOUTS.md). For repeated dense queries, [compile the same plan to C++ and Metal](NATIVE.md) with `plan.native()`. The native runtime recomputes equivalent inputs after score edits. The Python measurements below are for the original elimination path.

## Choosing an answer

* `count()` counts feasible assignments. Repeated domain entries have separate multiplicity. `exists()` and `first()` use the same feasibility plan. The latter returns a witness or `None`. Its choice can depend on elimination order.
* `minimum()` and `maximum()` return an `Answer(value, count, witness)` with the optimum, its exact multiplicity and one assignment. An empty feasible set gives `Answer(None, 0, None)`. Omitted scores are zero.
* `matches()` enumerates in original Cartesian product order. Its packed output can exceed the budget even when finding the optimum is cheap.
* `explain()` shows original size, extracted terms, retained axes and arithmetic choices, plus statistics for the last query. The planner materializes local tables at construction time. It skips score tables during feasibility reduction. It reuses the tables and packed masks, and runs elimination afresh for each request.

### Which distinctions can disappear?

The frontend expands fixed generators, sums and conjunctions. It reads the individual coordinates used in each term and tabulates the term on those coordinates alone. A coordinate drops out of that table if all of its slices agree.

The [eliminator](solve.py) then compares the complete slices for each value of an axis across every relevant table. Two values can share a representative if these slices agree for every assignment of the other coordinates. Replacing coordinates one by one proves the combined replacement is safe. Hash collisions still require equality. A separate multiplicity per representative preserves counts. For six coordinates in 0…59 constrained to have distinct residues modulo 6, this reduces 46,656,000,000 assignments to 46,656 classes and gives 6! × 10⁶ solutions. No residue grouping was supplied by the caller.

After grouping, the solver repeatedly chooses the variable with the smallest immediate join. Costs add, counts of independent subproblems multiply and ties add. Saved choices reconstruct a witness in reverse. A dense dependency graph can still require the entire Cartesian product. Set `merge=False` to measure or avoid the grouping step.

### Additive limits and ordered results

[Exact sums over ranges](SUMS.md) can bypass the split for counting or existence under one arithmetic-progression limit. The direct range API also handles ordered ranks without materializing large domains.

For constraints such as `sum(cost[i][x[i]] for i in range(n)) <= cap`, the [packed solver](bitsets.py) looks for a balanced cut where each summand belongs to one side. Simple predicates may cross the cut. For each prefix it stores a bit per suffix. A sorted sweep of the two sets of subtotals produces all compatible suffixes for each cap. Intersecting those masks gives the feasible pairs. Enumerating the set bits preserves input order.

If the score also separates at the cut, each suffix has a fixed rank by score. Encode ranks in binary with one mask per digit. For each feasible row, start at the most significant digit and keep only zeroes whenever any remain. This preserves every tie for the best suffix. Adding the prefix score and comparing across rows gives the global optimum. A score crossing the cut falls back to scoring surviving pairs within budget. This method uses Python integers regardless of the elimination backend.

## Arithmetic and contract

* Use Python 3.10+, finite nonempty domains of integers, and undecorated, named, single-argument functions containing one return expression. Coordinates like `x[i]` must have assignment-independent indices. Fixed nested generators and filters are supported. Use repeatable iterables. Recompile after editing input data. Code is evaluated during compilation. Only use trusted, pure, deterministic expressions defined on **all** combinations, including expressions that Python might skip by short-circuiting.
* Integer arithmetic is mathematical. Domain entries are normalized through `operator.index`. Avoid operations on fixed-width scalars that can wrap inside your own functions. Convert external table reads with `int(table[...])` first. The frontend recognizes `np.all([...])` and `np.sum([...], dtype=object)`. General NumPy programs and dynamic control flow are outside its scope.
* Supported literal modular queries on one or two coordinates can select residues. For products and powers tested for divisibility by a small prime power, the planner can use capped prime exponents. [The example](../finite_demo.py) supplies `Factored({2: 10**9, 3: k})` and checks residues and divisibility without constructing the billion-bit input. Unsupported operations on factored values raise an error. The caller supplies the factorization.
* `backend='auto'` chooses NumPy if installed for joins of at least 4,096 cells when the original domain product is below 2⁶³ and the sum of maximum absolute term costs is below 2⁶². The latter leaves room for infeasible sentinels. Otherwise it uses arbitrary-precision Python. Force `'python'` or `'numpy'` for elimination. Forced NumPy rejects unsafe bounds. These checks protect the reducer, not arbitrary user code.
* `budget=2_000_000` bounds generator expansion, initial table cells, join cells and packed split size in separate passes. It is a planning limit, not a byte or CPU quota. Large domains, expensive user expressions and big integers can cost more. Plans that fail a size check raise `finite.BudgetError`. The heuristic can miss a better order or split.

## What happened on real searches?

[Replay code](../replay_finite.py) · [Plain Python raw results](replay-python.txt) · [NumPy raw results](replay-numpy.txt)

Median milliseconds on one Apple M1 Pro, including compilation of the finite plan and solving. After one warm-up per strategy, each round alternated which strategy ran first. Timings exclude the common construction of the research data, interpreter startup, import cost and independent verification. Python 3.13.12 ran three rounds, Python 3.12.12 with NumPy 2.5.5 ran eleven. Compare within each column.

| Radar triangle case | Original → grouped candidates | Optimal assignments | Python off → on | NumPy off → on |
|---|---:|---:|---:|---:|
| Diagonal 0 | 316,368 → 316,368 | 3,277 | 350.14 → 355.26 | 5.42 → 5.66 |
| Diagonal 1 | 864,000 → 175,616 | 164,966 | 887.76 → 244.30 | 11.20 → 5.91 |

The minimum was zero throughout. On diagonal 1 grouping improved time by 3.63× in Python and 1.90× in NumPy. The smaller case paid for grouping without reducing the search. The [native loops](../kernels/replays/README.md) remain faster on these examples and return a different output. This comparison isolates grouping within the finite solver.

For Aachen, each of two data sets and three policies yielded the same ordered list as the original verifier. The planner split eight choices of five values into 625 prefixes and 625 suffixes. It checked 69 or 29 additive windows using 86,250 or 36,250 subtotals. A separate objective minimized the sum of absolute timetable shifts over the survivors using 1,250 partial scores and four rank masks. Direct scoring of every survivor verified the minimum, multiplicity and witness. These are results for the screen and its movement objective. They say nothing further about fleet optimality.

| Input | Policy | Survivors | Minimum total shift | Ties |
|---|---|---:|---:|---:|
| Code | Printed | 5,266 | 15 | 2 |
| Code | Java | 642 | 20 | 2 |
| Code | Both | 531 | 20 | 2 |
| Table | Printed | 825 | 40 | 6 |
| Table | Java | 13 | 45 | 1 |
| Table | Both | 13 | 45 | 1 |

From the compiler root, fetch the public research revision into a fresh data directory or reuse a checkout containing it. The replay runs trusted code from the pinned revision.

~~~sh
python3 -B finite_test.py
mkdir -p out
git init -q out/data
git -C out/data fetch --depth=1 https://github.com/scottleibrand/squarefree-remainders.git 5f2c287da05faae72e0ac2b982b825dd97e15c3c
python3 -B replay_finite.py --repo out/data --backend python --rounds 3
# Optional, with NumPy installed
python3 -B replay_finite.py --repo out/data --backend numpy --rounds 11
~~~

## A different reduction for whole periods

The [period counter](coverage.py) answers how many inputs hit exactly j shifts over one complete product of the prime powers, for a *fixed* validity mask. The JSON output contains exact decimal strings for the period length, counts, passing total and one witness per occupied bin. Empty bins have null witnesses. Use `--valid 0xff` to restrict the mask. Omit it to include every shift.

~~~sh
python3 -B emit.py loops/search.py out/full --period
python3 -B period_demo.py
~~~

For each modulus, solve the linear congruences and assign weights to the possible hit masks. This accounts for collisions and slopes that share a factor with the modulus. Distinct prime powers allow independent choices by the Chinese remainder theorem. Compute unions for exceptional moduli first, retaining the labels that later rows can distinguish. When every remaining modulus offers the empty mask with weight e and every single bit with common weight w, only the number j of marked labels matters. Of k choices, j keep the count at j and k−j increase it by one. The two transition weights are **e + jw** and **(k−j)w**. Store one representative per occupied state and combine its local residues to recover a witness.

For [the bundled scan](../loops/search.py), the 249 primes from 5 through 1,600 give a 1,346-digit product. The counter used at most 17 histogram states. [The demo](../period_demo.py) checks all bins by an independent binomial identity and all 17 witnesses by direct evaluation. This computes the exact full-period distribution of the selected sieve. The actual 65-bit search has interval boundaries and candidate-specific masks, so it still requires a separate search.

[Coverage.exact](Coverage.lean) proves equality between labeled choices and the compressed recurrence for any sequence of regular rows and any terminal payoff depending on cardinality. Run Lean 4.35 with `lean -DwarningAsError=true finite/Coverage.lean`. [Period certificates](../VERIFICATION.md) add root classes, weights and coprimality checks. Exceptional row assembly, reconstruction and emitted code rely on executable tests. [The test suite](../finite_test.py) includes 100 random graphs, 100 inequality systems, 100 weighted mask products and 80 small complete periods with direct enumeration.

### Retire labels when the remaining rows treat them identically

The Python function `union_counts(rows, valid)` also accepts arbitrary weighted mask choices up to 256 labels. The emitted native scan still permits at most 30 shifts. The default 200,000-state budget still applies to intermediate exceptional-row tables.

Each row distinguishes every label touched by a multi-bit mask. Among the remaining labels, keep those whose singleton weight differs from the most common weight, including zero for missing choices. Visit the most distinguishing rows first. Compute the union of distinguished labels for each remaining suffix.

After a row, the key consists of the whole union's population count and the identities of covered labels still distinguished in the suffix. Two states with that key differ only by a permutation of other labels. Every later row is invariant under that permutation, including multiplicities. Hence all continuation histograms agree. Save an actual representative with a chain of choices for reconstruction. Singleton choices of equal weight outside the next distinguished set can also be summed in two groups according to whether they add one bit or zero.

[Lean](Coverage.lean) checks the one-row reduction on anonymous positions with arbitrary transitions on the live state and the rule for retiring identical positions. The Python implementation, sorting, mask analysis and reconstruction rely on differential tests. A poor order can still be expensive.

Run `python3 -B coverage_bench.py` at the project root. The [raw comparison](coverage_bench.txt) uses repeated powers of two modulo prime squares. The control stores every labeled union and computes counts alone. Both algorithms include all weights. Three rounds alternate order with the rows already prepared.

| Positions | Labeled peak | Compressed peak | Compressed median |
|---:|---:|---:|---:|
| 64 | 3,214 | 147 | 1.50 ms |
| 110 | 3,234 | 147 | 1.52 ms |
| 111 | over budget | 147 | 1.71 ms |
| 137 | over budget | 3,234 | 32.74 ms |
| 160 | over budget | 126,467 | 1.71 s |
| 165 | over budget | over budget | — |

On the two smallest cases the counts-only control was faster at about 1 ms. The benefit here is the range of tractable exact calculations. These results cover this particular prime list on Linux x86-64 with Python 3.12. They say nothing about a first occurrence in a short interval.

## Keeping an exact union count within memory

`union_counts(rows, valid, budget=200_000, max_parts=1)` limits distinct dictionary keys in each exceptional transition. Each key retains the live labels and total hits. The previous layer and witness chains can coexist with the new layer. This is neither a byte limit nor a cap on all work. Exhaustion raises BudgetError without reporting a truncated answer.

Set `max_parts` above one to fix the cheapest exceptional rows first while the product of their numbers of choices fits. For example, 7 and 21 choices need 147 parts. Each part projects the remaining rows onto unfilled positions, adds weights for equivalent masks, and retains an original representative. The result restores the fixed hits, multiplies by the fixed weights and sums all parts. Peak states measures the largest part's largest layer. Counts are unchanged, witnesses can differ. The same options are available on `plan.period(...)`. This is an opt-in time/memory tradeoff. If even one part exceeds the state budget, the call still fails. The algebra for projecting masks and combining weights is in [Coverage.lean](Coverage.lean).

For counts alone, [connected pair corrections](PAIRS.md) can avoid enumerating disconnected combinations of repeated hits.
