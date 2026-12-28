# Boolean configuration counts

Use `finite.cnf.count(n, clauses)` when a large disjunction would make the
ordinary finite table expensive. This opt-in backend takes one-based signed
literals. All n bits are labelled, including absent variables. There are no
weights, projected auxiliaries, or implicit feature-model conventions.

The backend packs positive and negative literals into two Python integers.
It propagates units, multiplies independent component counts, branches on a
frequent variable and caches residual formulas. Free bits are accounted for
before cache lookup. Depth and cache size can grow very large. It is a
small-input alternative to building tables. Use a dedicated model counter
for difficult instances. Run `python cnf_test.py` for exhaustive comparisons.

## Let an agent propose a specialization

~~~python
from finite.guarded import prepare

q, lean_source = prepare(
    '(not x[1] or x[2]) if x[0] else x[1]',
    4, (True,), [[-2,3]])
assert q((True,)) == 6
assert q((False,)) == 4
assert q(()) == 10
~~~

The input is the actual expression text. It can use x indexed by constant
positions, Boolean literals, and/or/not and conditional expressions. The
proof covers ordinary Boolean tuples. The only agent proposal is a prefix
and a list of clauses. A fixed template produces a Lean proof of agreement
on the prefix, conditional dispatch correctness and the proposed answer.
Here reversing the implication preserves the count but fails equivalence.
Lean must be on PATH (tested with 4.35). Run `python guarded_test.py`.

A successful query object returns the cached answer only for the exact
Boolean prefix. Other tuple prefixes run the original expression over
all completions. Unsupported expressions, invalid proposals and failed
proofs stop preparation. A caller installing the optimization should keep
its existing implementation on failure. Run preparation offline.

## Verification boundary

Cnf.lean proves counting identities for splitting, forced and free bits,
and independent blocks. It assumes the applicable conditions, including
independence. Those proofs alone do not validate the Python counter.
For 1 to 10 features the guarded prototype additionally checks the actual
proposed count by kernel reduction over the entire guarded Boolean domain.
The bound keeps that exhaustive step small. Proof search can still fail.
The parser, restricted AST translation, variable mapping, Python dispatcher,
fallback, Lean installation and process invocation are trusted. Use a
trusted checkout and toolchain. No arbitrary source functions are accepted.
No speedup is inferred from caching a tiny count.
