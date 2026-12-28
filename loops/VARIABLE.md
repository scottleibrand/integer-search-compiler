# Candidate-dependent prime lists

The CPU compiler recognizes these three variations of [search.py](search.py). Change both loop headers, leaving the arithmetic and yield unchanged.

| Candidate tuple | Inner loop | Argument to `spec.plan(...)` |
|---|---|---|
| `x, valid, stop` | `for p in primes[:stop]:` | One prime list |
| `x, valid, group` | `for p in primes[group]:` | Array of prime lists |
| `x, valid, group, stop` | `for p in primes[group][:stop]:` | Array of prime lists |

The lists are supplied at generation time. Group indices and stops are unsigned 32-bit values supplied per candidate. Stops beyond the list end are clipped. Empty lists, repeated primes and empty prefixes are allowed. Each list must be nondecreasing. The compiler preserves the order of groups and does not reorder candidates. Adjacent equal selections are run together, allowing SIMD across candidates. Rapidly changing lists can spend most of their time in the scalar path.

~~~sh
# From the compiler root with the third variant in grouped.py
echo '[[5,7,11,13],[17,23],[19,29]]' > groups.json
python3 -B emit.py grouped.py out --prime-groups groups.json
# For the first variant instead
python3 -B emit.py prefix.py out --lower 5 --upper 200000
~~~

Include the generated `variable.hpp` in a C++20 program compiled for the target CPU. The file contains its tables' input values. There is no sidecar file. Instantiate once and reuse the plan.

~~~cpp
isc_variable::Plan plan; // optionally supply the shared high word of x
plan.scan(count, xs, valid, groups, stops,
    [&](uint32_t i, uint32_t hits, bool pass) {
        if (pass) save(xs[i], hits);
    });
~~~

The inputs are arrays of 64-bit low words and 32-bit valid masks, group IDs and limits. Count is 32-bit. Pass nullptr for unused selectors. Keep inputs immutable during the scan. The callback sees **all** masks in input order, including rejected candidates. Filter by pass to implement yield. An out-of-range group throws and earlier callbacks can already have run. For a known uniform selection, `plan.run(group, stop, count, xs, valid, callback)` selects the given prefix explicitly regardless of the original loop shape.

## Windows that cross a machine-word boundary

Use `Plan(H,L)` for an arbitrary starting index H times 2^64 plus L. Both arguments are unsigned 64-bit words and default to zero. Supply unsigned 64-bit **offsets** in xs. For example, `Plan(0, UINT64_MAX)` with offsets 0, 1, 2 tests 2^64−1, 2^64, 2^64+1 in that order. The arithmetic is exact even when the logical index plus the offset exceeds 128 bits. The callback returns an array index, so keep the original origin when converting answers back. Shift enclosing progressions and roots by that same origin.

For a fixed list, call `parse(source).window(primes)` or use `python3 -B emit.py loops/search.py out --window`. This selects the CPU header used above. Both selector arrays are then unused and can be null. Fixed-list `plan()` retains its earlier CPU and device paths. Group and prefix scans always support the two-word origin.

## Arithmetic and scope

Up to one million rows total across up to one million groups. Moduli must be odd prime powers below 2^36. At most eight million table cells are allowed, including duplicates. Non-power shift families use complete tables. For consecutive powers of two, a modulus larger than the last target only needs a power-of-two test. Colliding targets use full masks.

For the AVX-512 IFMA path write the low word as hi times R plus lo. With affine scale a, first reduce a times R and the high-word bias modulo q. Bound the sum before reduction by a(R−1) + (max_q−1)·2^64/R. If no supported split fits below B = 2^52, the scalar version is used. The floor reciprocal needs at most one correction. For a power target up to t and a folded value at most C, the ceiling reciprocal is safe at every true hit when q > floor(tB/(B−C)). On an overshoot at a non-hit the wrapped lane is at least B−q, strictly above B/2 and below B. It cannot be a power of two. Define ISC_DISABLE_IFMA to force scalar execution.

[Variable.lean](Variable.lean) checks the offset bijection, 128-bit bias bound, origin translation, prefix clipping, strided selection, ordered concatenation, folding and the strict reciprocal guard. [Reciprocal.lean](Reciprocal.lean) checks quotient bounds. These are algebraic proofs. The parser, emitted instructions and integration are tested separately by `python3 -B loops/variable_test.py`. There is no GPU backend or whole-period summary for variable scans.
