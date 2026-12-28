# Compile a divisibility search loop

[CPU schedules and benchmarks](CPU.md) · [Source loop](search.py) · [Lowering and code generation](lowering.py) · [Measurements](RESULTS.md) · [Apple Silicon replay](apple/README.md) · [Reproduction guide](reproduce.md) · [Batch scan backends](BATCH.md) · [Full-period counts](../finite/README.md#a-different-reduction-for-whole-periods)

The input is a restricted Python generator. For each candidate it checks which shifts leave a multiple of at least one selected prime power. It counts the marked positions allowed by that candidate and returns the survivors. This is the actual direct filter of the 65-bit route A search ([bundled source](route/low65.cpp)). The same calculation also verifies candidates from long progressions using all positions as the allowed set.

The loop compiler reuses the [integer expression frontend](../views.py) to extract an affine expression in the candidate. Its new analysis identifies a reduction by bitwise OR over the prime and shift loops. Because OR is associative and idempotent, the code can group tests by modulus, replace sets of tests with cached residue tables and split each candidate across lanes. It preserves the entire bit mask as well as the decision to emit. This matters when a later check needs more than a count.

## Running it

Python 3.10 or newer. No third-party Python modules. The CPU test uses a C++20 compiler supporting unsigned 128-bit integers. The integrated harness runs on CPU by default and also tests Metal on supported Macs. Run from this directory with assertions enabled.

~~~sh
python3 -B emit.py search.py /tmp/route-generated
python3 -B test.py
python3 -B bench.py 1 4 47 888 12 --modes 012345678 --audit 12345678
python3 -B results.py
~~~

The emitter writes a C++ header, a Metal source file and a data file for the requested prime interval (inclusive from 5 through 1600 by default). Inspect the [generated sources](example/) or use another output directory. The harness and tests generate into temporary build directories and remove the binaries on exit. The binary file is little endian. It contains the 48-byte rows (modulus, reciprocal, eight byte weights, lookup offset, reduced bias), followed by one 64-bit CPU reciprocal per row, then the lookup cells. [The host adapter](bridge.mm) binds those fields. The emitted CPU entry point takes a callback for each result. Metal returns each mask with bit 31 reserved for the threshold flag. The host compacts survivors before final verification.

## What is automatic

1. Match the complete loop, checking the operator, iteration order, reduction, validity mask, threshold and outputs. No user code runs at compile time. The frontend accepts a positive affine coefficient, nonnegative bias, up to 30 shifts computed from the loop index and literals, and a prime exponent from one to four. It rejects unsupported shapes, modified side effects, inconsistent domains and unbounded table layouts.
2. For each q = p^k, compute the residue of the affine expression once. Every shift with the same residue hits. If two shifts coincide modulo q, cache their OR. If none coincide, use one byte per residue with index 31 as the no-hit sentinel. The result is masked back to the number of shifts.
3. If the shifts are consecutive powers of two and q exceeds the largest shift, a power-of-two test on the residue returns the bit directly. The first 52 of 249 moduli in this search use tables. The other 197 need no table. The tables occupy 995,764 bytes.
4. Scalar C++ uses the high half of an unsigned 128-bit product with a precomputed reciprocal to reduce the 64-bit index before applying the affine expression. Metal normally folds the low 24 bits into one affine value shared by all rows. For the upper five bytes it uses weights a·256^j mod q. If any row could overflow, all rows use the original eight reduced byte weights. A compile-time bound on the largest dot product plus bias ensures exact unsigned 32-bit arithmetic. Both reductions use a floor reciprocal. The provisional quotient can be at most one too low, so one correction suffices.
5. Metal emits an independent-thread kernel and a cooperative SIMD-group kernel. The independent kernel requests eight-way unrolling for loops of at least 32 rows. The cooperative kernel keeps its original scheduling. Dispatch and CPU task partitioning remain host responsibilities. Both generated schedules can replace just the direct filter or both filter sites.

## Scope and checks

The generator compiles the loop in search.py, not arbitrary Python control flow. It does not translate the entire surrounding C++ program or factor integers. The benchmark adapter supplies the existing progression generator, CPU long-row sieve and exact final check. All modes share the same host scheduling, work partition and survivor checks. In generated paths the direct pass is already strong enough to imply the all-position threshold, so the redundant second test is omitted. Modes 6–8 restrict compilation to that direct site. Modes 3–5 also batch the all-position checks on long-row survivors. Upper-level search identities and per-site counters are checked with the original implementation.

[Tests](test.py) use independent unbounded Python arithmetic, edge cases including zero and the largest unsigned 64-bit input, and deterministic random values. They cover the production loop, an 18-shift variant with collisions, a table-free domain, an affine prime-cube example and a case with repeated residues. [Backend checks](check.cpp) compare masks and threshold decisions for every candidate. The [Lean checker](../VERIFICATION.md) verifies the projection rules, lookup data, arithmetic parameters and period obligations. Frontend extraction and GPU scheduling remain trusted.
