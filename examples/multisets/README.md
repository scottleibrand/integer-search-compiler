# Discovering shared work across different inventories

Suppose a batch asks how many distinct samples of size k are possible with
given quantities of each type. Copies within a type are interchangeable.
For categories with counts 3 and 4 there are three choices of size two,
namely (0,2), (1,1) and (2,0). This also counts two-row contingency tables
with fixed column totals and a fixed first row sum. It does not count
assignments of individually labeled records or compute a probability.

The SDK can infer a reference inventory from the batch **even if nobody
asked about that inventory**. It recognizes permutations, learns which
capacities recur, and reconstructs each answer after a few changes. A wrong
guess can cost time. The arithmetic always accounts for the actual differences.

## Try it

~~~python
import isc
from examples.multisets.source import inventory_counts

site = isc.Site(inventory_counts)  # accepts the two reviewed SymPy loops
q = [({'a': 3, 'b': 4}, 2), ('ABAB', 2)]
assert site(q) == [3, 3]
print(site.plan, site.stats)

# Direct backend, no SymPy or FLINT required
requests = [([1, 2, 3]*24 + [j,j+2], 72+j%5) for j in range(1,9)]
report = {}
answers = isc.technique('submultisets')(requests, report=report)
assert len(answers) == 8 and len(report['plans']) == 1
print(report)
~~~

* For direct requests, pass plain lists or tuples of nonnegative Python
  integer capacities and an exact integer target. Results are Python
  integers in request order. A target outside the support gives zero.
  Unsupported inputs or an over-budget batch return None. The default
  budget of two million limits dimensions and estimated operations.
  It is a heuristic, not a byte or wall-clock limit.
* For SymPy, scan [the examples](source.py) with
  `python -m isc scan examples/multisets/source.py`. Review a match before
  opting in. The source wrapper accepts a plain list or tuple of pairs.
  Each nonempty bag is a string, a sequence of plain integers or strings,
  or a dictionary with those key types and positive integer multiplicities.
  Targets must be plain integers in range. Stable inputs, unmodified library
  internals and ordinary SymPy nC semantics are assumed. A stale binding,
  unsupported request or keyword call sends the entire batch to the original.
  The broader `--opportunities` scan flags other nC calls for review only.
* The planner never imports a polynomial library just for a short batch.
  If python-flint is already loaded, it considers delegating full
  high-multiplicity products. Use `propose=None` to disable delegation.
  The standard-library prefix calculation works on its own.
  A trusted custom callable `propose(caps)` can supply a complete low-to-high
  coefficient list or tuple of plain integers. Its inputs are the immutable
  common capacities, clipped to the maximum required degree. The checker
  treats returned numbers as untrusted. Rejection or an ordinary exception
  selects the prefix implementation. Plugin code runs locally without isolation.

## Selection and verification

1. Complement a request above the midpoint. Ignore zero capacities.
   With at most four binding bounds, use stars and bars with signed
   inclusion-exclusion. A huge target need not imply a huge array.
2. Sort the capacities and combine exact duplicates. Within a dimension,
   estimate a typical multiplicity for each capacity by majority across
   distinct shapes. If this changes the dimension, try medians by sorted
   position. Price the correction from the actual differences. Limit this
   route to three replacements. A rejected estimate leaves the remaining
   methods available.
3. Compare with sharing an intersection of factors. Build one row, take
   a prefix sum per free coordinate, then impose the missing bounds by
   shifted subtractions. Limit those corrections to five factors. Separate
   unrelated jobs when the estimates favor that. Inspect `plans` in the
   report for the selected strategy, backend and reason.
4. For an inferred reference row, replacing capacity a by b multiplies its
   generating function by (1−x^(b+1))/(1−x^(a+1)). Undo the denominator
   by summing a short arithmetic progression of coefficients and apply the
   numerator by subtraction. This can be cheap even if the intersection
   across all inventories is empty.

**Certificate.** For caps c and d coordinates, choose a power of 256 called B
strictly greater than the product of all (c+1). Pack proposed coefficients
as base-B digits of Q, checking length and bounds. Verify the integer equation

~~~text
Q (B−1)^d = product(B^(c+1)−1)
~~~

Both sides use exact shifts and subtractions. The digit bound prevents
carries. Equality determines every coefficient because the nonzero multiplier
cancels. There is no random evaluation or collision probability. Verification
can be more expensive than the computation, so the planner accounts for
the full degree, the size of the packed value and factor repetition.

[Lean](../../isc/Multisets.lean) proves digit recovery from explicit
allocation totals, certificate soundness, reordering, reflection, truncation,
the Pascal recurrence for the sparse route, prefix sharing, and recovery
from an inferred reference. It also composes accepted coefficients with
both sharing methods. The Python scanner, guards, planner, arbitrary-precision
operations, math.comb, SymPy and FLINT implementations are outside that
model. The fused two-edit loop is tested against the mathematical recurrence.

For a separate kernel replay use [Certificate](../../isc/multiset_proof.py)
with the complete, untruncated base, proposed coefficients and optional
(capacities, target, claimed count) triples. Claims may add coordinates to
the base or replace coordinates without changing its dimension. The generated
proof checks the actual integers and the required permutations. Replaying
large tables can be expensive. Keep generated certificates private if
the inputs are sensitive. [The driver](replay.py) uses the standard verifier.

## Results

**The main benefit was discovering shared work across different inputs.**
We counted possible class histograms in a fixed-size subset after hypothetical
label corrections. This uses real class totals from the scikit-learn
[digits dataset](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_digits.html)
and UCI [Letter Recognition](https://archive.ics.uci.edu/dataset/59/letter+recognition) (David J.
Slate, 1991, CC BY 4.0). The experiment supplies the changes and sample
sizes. The benchmarks run the full counting function in [source.py](source.py).
They do not measure downstream classifier training or establish demand
from a dataset maintainer.

For digits, count histograms of size 800 among 1,797 records for every
ordered pair of different labels, moving one instance from the first class
to the second. Repeat for 1 through 30 moves. For letters use size 4,000
among 20,000 records and single moves. The SDK sees only the shuffled
resulting inventories and targets, with no edit log. Each batch reduced
to **one inferred reference row**. The subsequent 53, 942 and 552 distinct
shapes each required at most two factor replacements. Any exact duplicate
or permutation uses a result already calculated in the same batch.

Median milliseconds per batch, [samples and answer digests](results.json).
All answers matched. The last control gets extra information.

| Method | Digits, 90 | Digits, 2,700 | Letters, 650 |
|---|---:|---:|---:|
| SymPy nC loop | 82.73 | 2,437.70 | 25,166.95 |
| Grouped FLINT with truncation | 21.03 | 291.00 | 15,411.95 |
| Sliding-window DP | 34.63 | 690.42 | 7,301.19 |
| Inclusion-exclusion with combined shifts | 2.63 | 62.48 | 1,004.41 |
| SDK Site including guards and discovery | **1.24** | **18.94** | **26.82** |
| Handwritten with original totals and exact edits | 0.85 | 6.84 | 16.42 |

The SDK was **2.1×, 3.3× and 37.5×** faster than the best tested
independent general control. The handwritten control takes the original
class totals, builds one DP row and manually applies each edit. Prefer that
when the program already has the edit log and a suitable implementation.
No claim of optimal speed or mathematical novelty.

### Does library delegation help?

The same shared planner on direct capacity vectors, without source guards,
took 1.15, 14.82 and 24.19 ms using prefix sums. Forcing FLINT proposals
and checking the entire polynomial took 1.99, 15.57 and 153.75 ms.
The selector chose prefix sums in all three cases. The rule was tuned
on development workloads including digits. This is a heuristic.

For a separate constructed batch of eight requests with 72 shared
coordinates of capacities 1, 2 and 3, the selector used one checked
FLINT proposal. It took 0.46 ms compared with 0.56 ms for the shared
prefix path. Independent unchecked FLINT took **0.27 ms**. When the
library is already trusted and the work is small, use the library directly.
This example also exercises the separate Lean replay of all eight counts.

### Reproduction

Run at the repository root. The timed process used Linux x86-64, AMD EPYC
9V74, CPython 3.12.14, SymPy 1.14.0, python-flint 0.9.0, scikit-learn 1.8.0
and no gmpy2. Use Lean 4.35.0 for the model, negative tests and replays.
The benchmark verifies the downloaded data digest and rewrites results.json.

~~~sh
python -m isc scan --opportunities examples/multisets/source.py
python multisets_test.py
lean -DwarningAsError=true isc/Multisets.lean
curl -fL https://archive.ics.uci.edu/static/public/59/letter+recognition.zip -o /tmp/letters.zip
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -m examples.multisets.bench /tmp/letters.zip
python -m examples.multisets.replay
python -m examples.multisets.replay --digits
~~~

[Benchmark](bench.py) uses three shuffled rounds for the independent
controls, seven for the SDK, known edits and forced backends. Each method
starts its batch without a retained row. The SymPy loop clears its own
product cache at each batch. The other independent controls use exact
caching by sorted capacity vector and target. The repeated-coordinate
microbenchmark uses fifteen rounds of ten calls. Imports, input generation,
site construction and optional Lean replays are outside timed calls.
The timings include discovery, table construction, corrections, argument
checks on the Site path and the integer test for any external proposal.
This shared VM also ran compilation and verification during portions
of the experiment. Small timing differences are inconclusive.

`--digits` deliberately uses an independently checked FLINT core for
the same 90 answers, verifies the ordered digest against the benchmark
and proves each claim with kernel reduction. The normal timed run chose
prefix sums. The larger batches were differentially checked against all
the controls. We did not emit individual Lean proofs for those batches.
