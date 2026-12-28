# Counting in SageMath without constructing every object

[Driver](run.py) · [Raw timings and source hashes](results.json) · [Independent C++ control](control.cpp) · [Weighted counting API](../../finite/WEIGHTED.md) · [Lean proofs](../../finite/Weighted.lean)

**Use Sage’s own polynomial arithmetic for fixed-size submultisets.** For weighted integer vectors, the SDK can answer many neighboring targets from one calculation, including cases beyond the previous period budget. We tested actual SageMath 10.10 parents and Sage integers. The benchmark calls adapters directly and leaves the Sage installation unchanged.

## Source discovery

The opt-in scanner reports two leads inside methods. Neither passes the automatic source-equivalence check.

| Sage source | Why inspect this method? |
|---|---|
| [SubMultiset_sk.cardinality](https://github.com/sagemath/sage/blob/5311c3a3e7a29a72373067975c6ba44016f3d3bd/src/sage/combinat/subset.py#L1252) | The method iterates to count its results. |
| [WeightedIntegerVectors.__iter__](https://github.com/sagemath/sage/blob/5311c3a3e7a29a72373067975c6ba44016f3d3bd/src/sage/combinat/integer_vector_weighted.py#L213) | A finite enumerated class supplies an iterator. In Sage 10.10 its inherited cardinality method uses iteration. |

Both installed source files were byte-identical to these upstream revisions. The scanner cannot infer the meaning of an arbitrary iterator. Verify which objects are distinct, which constraints apply and whether callers actually need the objects. Only the count is optimized here.

## Fixed-size submultisets

A type with multiplicity c can contribute any number from 0 to c. To count choices of size k, extract the coefficient of degree k from the product of 1+x+…+x^c over types. Sage already implements this product. Group equal capacities and raise their factors to powers to avoid repeated multiplications.

The 30-type example with two of each type and k=30 has **18,252,025,766,941** distinct choices. The driver checks the answer by a separate binomial sum over the number of doubled types. The following methods use an already constructed parent.

| Time per count, µs | 8 types, cap 2, k=8 | 30 types, cap 2, k=30 | 100 types, caps 1–6, k=173 |
|---|---:|---:|---:|
| Existing enumeration | 23,532 | skipped | skipped |
| Sage generating polynomial coefficient | 110 | 44.2 | 305 |
| Sage grouped polynomial | 77 | **5.97** | **148** |
| SDK bounded sum | 57 | 30.7 | 2,951 |

Only the small example was enumerated. The other two columns give no measured enumeration speedup. A Sage change could use its existing polynomial tools directly. No dependency on this compiler is needed for that case.

## Weighted integer vectors

Each positive weight labels a separate nonnegative integer coordinate. Targets range from 999,937 to 1,000,000 inclusive. The [window algorithm](../../finite/WEIGHTED.md) needs one row for all 64 targets in each of the last two cases. The previous sum planner declined both at its default budget. Their counts at one million are 128,887,367,307,501,225 and 256,538,729,624,383 respectively.

| Time per batch of 64, µs | 1,2,3,4,5 | 7,11,13,17,19 | 37,41,43,47,53 |
|---|---:|---:|---:|
| Sage FLINT dense inverse | 84,885 | 102,885 | 135,321 |
| Sage FLINT shared polynomial window | 992 | 858 | 2,269 |
| Standalone C++ digit extraction | 116 | 296 | 680 |
| SDK native core | **75** | **61** | **114** |
| SDK from Sage parents, returning Sage integers | 199 | 213 | 137 |
| Already populated Python DP, returning Sage integers | 11 | 9 | 9 |

The core and independent C++ control both take ordinary integers and return Python integers, including conversion across the native boundary. The SDK used five windows for the first column and one for each other column. The independent control uses low-to-high digit extraction in a single native call, truncating the numerator at every step. The shared FLINT control uses the SDK’s high-to-low mathematical identity with Sage polynomial operations. The retained control excludes table construction. Fresh Python DP took 304–315 ms. The table is attractive if it is already available.

**The independent C++ control won every single-target comparison.** On the two high-period examples it took 7.3 and 13.9 µs, versus 17.9 and 50.3 µs for the SDK core. The batch gain of 4.8× and 6.0× over that control is specific to repeated related work. The Sage adapter includes reading and checking existing parents and constructing Sage integers. At target 100 with weights 1–5 a short Python DP took 21 µs, the SDK adapter took 69 µs and enumeration took 203 ms. Prefer the simple DP at that scale.

A concrete way to request counts from a Sage Python session is

~~~python
from sage.all import ZZ
from finite import weighted_counts
weights = [37, 41, 43, 47, 53]
targets = range(999937, 1000001)
values = list(map(ZZ, weighted_counts(weights, targets, native=True)))
assert values[-1] == 256538729624383
~~~

## Reproduce

Run from the compiler checkout with SageMath 10.10, CPython 3.12 and a C++20 compiler supporting unsigned 128-bit integers. We used conda-forge sagelib and FLINT 3.5.0 on Linux x86-64. The benchmark writes results.json.

~~~sh
export PYTHONPATH="$PWD"
combinat=$(python -c 'import sage.combinat as c; print(next(iter(c.__path__)))')
python -m isc scan --opportunities "$combinat/integer_vector_weighted.py" "$combinat/subset.py"
python -m sage.doctest --environment=sage.all "$combinat/integer_vector_weighted.py" "$combinat/subset.py"
python -m examples.sage.run
python weighted_test.py
lean -DwarningAsError=true finite/Weighted.lean
~~~

The two unchanged Sage modules passed 64 and 281 doctests. Independently, the driver compared the adapters with actual cardinalities and explicit lists on 324 small submultiset and 360 small weighted parents. It checks every large weighted result against Python DP. The large targets are constructed workloads. We have no measurement of demand or end-to-end application speedup.

Timing runs discard one warm-up and shuffle methods within each round. The JSON records all samples, loop counts, seven-round medians for the fast methods and three-round medians for dense tables and small weighted enumeration. Parent construction, imports and builds are outside the timed queries. The SDK native build took 2.45 seconds. A one-off query cannot justify it. The adapter assumes these reviewed classes and fields, with stable inputs and no extra predicates. Lean verifies the counting model and the arithmetic bound. Python integration and C++ execution rely on tests.
