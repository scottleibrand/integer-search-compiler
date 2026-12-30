# Guarded optimization SDK for agents

[Project overview](README.md) · [Agent instructions](skills/guarded-integer-optimization/SKILL.md) · [Tests](sdk_test.py) · [Example proof receipt](examples/guarded/receipt.json)

Start with a measured hot function. Keep the original callable. If it matches
a supported template, the SDK builds a worker from the same Lean definitions
that passed the proof. An unsupported shape, a failed build or a request
outside the proved guard leaves the original path available.

For broader searches, the [catalog](isc/catalog.py) exposes the other compiler
backends and command-line tools. These require explicit modeling. A catalog
entry alone gives no assurance of equivalence to your source.

## Find related calls before modeling them

Use [runtime discovery](examples/runtime/README.md) when the reusable unit
may span many requests. It complements the static scan. Import the relevant
libraries and wrap a trusted fixture in `with isc.observe(paths="src") as trace:`.
Then inspect `trace.report()`, `trace.reuse()` and `trace.candidates()`.
Use `plan = trace.tune(fn, batches=100)` on a reviewed, tractable candidate
to compare eligible routes for 100 expected batches. Call `trace.clear()`
to release observations. Time `plan.batch(requests)` on fresh positional
argument tuples. The observer itself never replaces a live call.

For [scikit-learn decision threshold tuning](examples/grid/README.md), use
`plan.wrap(tuner)` before a new fit. The observer recognizes the scoring loop
inside an unmodified `TunedThresholdClassifierCV`. Calibration compares
four algorithms against every recorded fold, without refitting a model.
Clear the trace to release scores and labels.

The selector uses explicit adapters and Python/native backends.
For supported pair expressions it first replays a source-specific Lean
certificate. Each path has a [documented trust boundary](VERIFICATION.md#runtime-discovery).
This is a separate interface from Suite and its compiled Lean worker.

For [exact two-sample ranks](examples/shift/README.md), generate a
standalone Lean program with `isc.technique('certified_ranks')()`.
Append Lean code using RankExact.counts, RankExact.cutoffs or
RankExact.intervals. Run Lean 4.35.0 on the result. These functions
use exact integer arithmetic and come with proofs about the code called.

## Five-minute trial

Use a trusted checkout on Linux, CPython 3.12, Lean 4.35.0 on PATH and a C
compiler. Linux was tested on x86-64. The worker uses Lean's shared library
where available and otherwise tries leanc. The older native backends require
C++20. Some of the older proofs need Mathlib. The new rules use Std.

Run from the checkout root. To use the library from another project, put
this checkout on PYTHONPATH in an isolated environment. There is no registry
or installation step. Because older backends use top-level names such as
`views` and `native`, avoid mixing checkouts in the same interpreter.

~~~sh
python -m isc catalog
python -m isc scan examples/guarded/hot.py
python -m isc check --export proof-run
lean -DwarningAsError=true proof-run/Guarded.lean
python sdk_test.py
~~~

The export directory must be new. The receipt records the Lean version,
template hashes, generated Lean hash and axiom reports. It covers the suite,
not a particular application file. Save the application revision and benchmark
inputs alongside it. Use `--fresh` for a clean replay. A private, user-owned cache reuses
compiled workers across processes. It checks the code, template hashes,
toolchain and platform identity, receipt and binary digest. Treat it as
trusted local state. Bypass it with Suite(cache=False) or ISC_CACHE_DIR=off.
The loader retains up to 32 worker entries. A cache hit reuses the original
proof result. It does not independently replay the proof.

~~~python
import isc
from examples.guarded.hot import crossing

with isc.Suite(only=['threshold'], strict=True) as suite:
    first = suite.wrap(crossing)
    assert first(100, 3, -8, 184) == 64
    assert first(10, -1, 7, 6) == 0       # runs crossing
    assert first.stats == {'optimized': 1, 'fallback': 1}
    print(isc.assess(first, (2_000_000, 31, -15, 59_000_000), calls=500))
~~~

Build once per application session. Use `strict=True` in CI so a missing tool
or rejected proof fails visibly. The default records `suite.error` on setup
failure and keeps the source callable. A busy worker serializes calls. A
timeout, protocol error or worker exit disables it. The default request
timeout is ten seconds. The fallback has no deadline. Close the suite using
a context manager. For a search whose enumeration would be infeasible, use
`first.try_fast(...)` and handle **None** explicitly. Zero is a valid answer.
A failed optimization is never permission to start a multi-year search.

## Emit plain Python

`python -m isc emit PATH...` prints rewritten functions, or a patch with
`--diff`. It never imports or edits the target. By default the fast path goes
above the original loop, behind an exact integer type check, so floats, NumPy
scalars and subclasses behave as before. `--int-only` drops the check and
the loop. Use it only when every caller passes plain integers.

| Loop | Replacement |
|---|---|
| first `i` in a range where a linear comparison holds | ceiling division, for any sign of the slope |
| sum of a linear expression over a range | closed form |
| count of pairs `x`, `y` from two list parameters meeting a linear comparison, with `y` having coefficient 1 or -1 | sort and bisect |

The loop is read symbolically instead of being compared with a template. `for`
and `while`, temporaries, start offsets, any of `<`, `<=`, `>`, `>=`, products
of parameters and any constant, parameter or integer expression returned
on a miss are accepted. It works in methods and nested functions if the
loop uses only parameters. `--explain` gives a line and reason for each function
with a loop that was left alone.

The emitter compares each rewrite on up to 400 small random inputs. Only
recognized arithmetic runs. By default it skips trials beyond a five-million
iteration budget per function and declines loops with too few remaining
nonempty trials.

Use `--prove` (Python API `emit.rewrite(source, verify=True)`) for large fixed
bounds such as `range(1000000000)`. In over-budget trials a second calculation
uses the original bounds and one-iteration body. It pairs endpoints for affine
sums or binary-searches a rising comparison after checking the endpoints.
A binary search wider than 512 bits is declined. The CLI reports these
probes separately. Emission requires Lean to prove the modeled result for all
integer inputs. A failed proof produces no patch. `--export FILE` writes
a new proof file without overwriting an existing path. Export alone does
not enable large-range probes.

Before checking or exporting a proof, the emitter rebuilds the Python from
the model and checks that it matches both the code tested and the lines
prepared for output. Every modeled divisor must be a positive literal or
guarded by a positivity test on that same expression. Lean proves the
arithmetic in the model. Reading and rendering Python, type checks, the
value returned on a miss, and Python's `sorted` and `bisect` remain trusted.
The proof file alone cannot detect later edits to a patch.

Microseconds per call on one Linux x86-64 cloud guest, CPython 3.12, best of five.

| Example | Original | Emitted | `--int-only` |
|---|---:|---:|---:|
| `crossing`, answer near 1.9 million | 72,212 | 0.26 | 0.22 |
| `crossing`, answer 10 | 0.32 | 0.25 | 0.19 |
| `crossing`, answer 0 | 0.10 | 0.23 | 0.18 |
| `cost`, 2 million terms | 97,436 | 0.29 | 0.25 |
| `cost`, 5 terms | 0.18 | 0.18 | 0.15 |
| `feasible`, 3,000 by 3,000 | 231,929 | 577 | 432 |
| `feasible`, 3 by 3 | 0.54 | 1.33 | 0.74 |

Tiny inputs can get slower. Expect few matches in mature code. A scan of
the standard library, SciPy, SymPy, scikit-learn, NetworkX and statsmodels
found none. Rank counts still need the worker or the
[native backends](finite/SUMS.md). Run `python emit_test.py` to test the
emitter. With Lean on PATH the default test checks the curated examples and
60 generated rewrites. Run `python emit_test.py --prove-all` for every accepted
rewrite in the test corpus. Both modes test rejection of five damaged models.
The scanner assumes ordinary Python built-ins and static bindings. Review
the diff before applying it, especially in dynamically modified namespaces.

## Check proposals, batch calls and pin the application

~~~python
from isc import Suite
from examples.sites.port import exceed

with Suite(only=['rank_limit'], strict=True) as suite:
    f = suite.wrap(exceed)
    assert f.check(1, 3, 4, 5, 1) == 1
    assert f.check(2, 3, 4, 5, 1) is None
    assert f.try_many([(3,4,5,1), (3,4,0,0)]) == [1,0]
    site = f.receipt(revision="your-application-commit")
    assert f.matches_receipt(site)
~~~

The candidate is separate from the source arguments. The rank checker
derives its own cumulative values from a bounded prefix or periodic table.
It proves the first strict crossing using monotonicity and the preceding
count.
Zero and no-hit are valid answers. A missing checker or a rejected proposal
returns None. The batch method takes tuples of positional arguments and
returns a list with None for each refusal. It sends one packet and waits
for one complete, matching response. The timeout covers the batch.

Save the JSON site receipt with benchmark results and caller-supplied
revision. matches_receipt checks current code, bindings, toolchain,
templates, executable and SDK identity, excluding timing, cache-hit status
and the revision label. The label is metadata, not a verified VCS claim.

[Rank statistics](examples/sites/README.md) and [binary classifier
thresholds](examples/sweep/README.md) have explicit adapters. Static scan
reports them separately. Use `isc.Site(function)`
only on reviewed matches. The signed-rank adapter can prepare multiple
sizes with `site.prepare(sizes)` and release them with `site.prepare([])`.
These are experimentally checked implementations with algebraic proofs,
outside the automatic Lean worker. See also the separate
[modeled assembly experiment](pilot/README.md).

For binary scores, `isc.technique('thresholds')(y, scores)` computes
ascending, tied confusion counts once for any number of objectives.
`isc.technique('maximin')(y, scores)` selects the cutoff maximizing the
worse of recall and specificity, then balanced accuracy, then preferring
the lowest cutoff. Both return None outside the [input contract](examples/sweep/README.md).
For the exact scikit-learn loop, `isc.Site` supplies automatic fallback.
For arbitrary requested cutoffs, `isc.technique('threshold_grid')(y, scores, cuts)`
returns the same four counts and cutoffs in caller order or None on decline.
See the [grid contract and available methods](examples/grid/README.md).

## Related counts with different inputs

For SymPy `nC` loops, scan [these batch examples](examples/multisets/source.py)
and use `isc.Site` on a reviewed match. Inspect `site.plan` after each call.
For an explicit list of (capacity vector, target) requests use
`isc.technique('submultisets')(requests, report={})`. This identifies
hidden shared products, including reference inventories absent from the
input. It chooses sparse counts, prefix tables or independently checked
polynomial delegation. Try the [benchmark and concrete Lean replays](examples/multisets/README.md).
This adapter works outside the generic integer worker.

## Sharing intermediate results

`isc.scan` and `python -m isc catalog` identify participating rules with
`shared_intermediate`. This field indicates a possible common computation.
The worker discovers compatible inputs at runtime. Use `f.try_many(rows)`
for one wrapper or combine different functions from one suite.

~~~python
from isc import Suite
from examples.guarded.hot import ranks
from examples.sites.port import exceed

with Suite(only=['ranks', 'rank_limit'], strict=True) as suite:
    count, limit = suite.wrap(ranks), suite.wrap(exceed)
    calls = [(count, (3, 4, 5)), (count, (3, 5, 5)), (limit, (6, 3, 7, 5))]
    report = {}
    assert suite.try_many(calls, report=report) == [15, 16, 3]
    assert report['rank_table'] == dict(builds=1, users=3, units=7)
    assert suite.try_many(calls, share=False) == [15, 16, 3]
~~~

The optional report contains only reused groups. `builds` counts prepared
values, `users` counts requests served and `units` sums their maximum
widths, once per group. For ranks these are prefix entries. For pairs
they are input elements in sorted lists. The two input sequences must
match in value and order. Budgets may differ.

Each batch plans afresh, preserves order and returns `None` for each
refusal. A protocol failure discards the batch. Single calls are immediate
and no inputs persist in a cross-call cache. The planner allows at most
256 shared entries and 2,000,000 total width units per family. Other
requests use independent guarded evaluation. These caps exclude input
storage and temporary memory. Compare `share=False` on the same calls.

The [rank benchmark](examples/sharing/README.md) shows how different
dimensions, scores and even count versus cutoff questions can share a
table. For a modeled workload with trusted native execution, use the
separate [CPU batch](finite/SUMS.md#shared-rank-queries). It requires
explicit selection and has different verification coverage.

## How to choose work

1. Profile a representative, trusted workload using
   `python -m cProfile -o app.prof app.py`. Run
   `python -m isc scan app.py --profile app.prof`. The scan parses files
   without importing the application. It ranks top-level functions by
   cumulative seconds and includes unmatched profiled functions. Profile
   files themselves must be trusted. Times include child calls and can overlap.
2. Read the exact template before wrapping a function. A static hit is a
   lead. The live check also compares code with the parsed file and rechecks
   the function and relevant global bindings on every call. Refuse changes
   in numeric semantics, input order, duplicates, tie rules, exception
   behavior or observable side effects. Retain a slow oracle.
3. Use `isc.assess(wrapped, args, control=tuned_function, calls=expected)`
   on **tractable, repeatable** inputs. It runs the original and optional
   control, checks the answers, rejects fallback timings and reports raw
   samples, medians and break-even calls. Net savings use the faster
   baseline and charge the entire suite build to one port. Recheck the
   application end to end, including preparation and I/O. Keep an existing
   faster path. Do not enable a change based on an enumeration ratio alone.
4. For production-scale cases, use independent counts, certificates or
   archived answers. Test the guard's edges, the original fallback, the
   zero-result case and deliberately wrong proposals. Repeat after changes
   to source, templates, compiler or toolchain.

[Examples and measurements](examples/guarded/README.md) include a case where
optimizing the existing native implementation was the better choice.

## Find opportunities inside methods

Use `python -m isc scan --opportunities src/` or
`isc.scan(paths, opportunities=True)` to inspect expressions within
functions, methods and nested functions. The optional pass flags counts
by iteration, materialized counts such as `len(list(...))`, repeated
confusion matrices in distinct-threshold loops, possible multiset counts via nC, and iterators of finite
Sage classes that may inherit a counting method. It reads syntax without
importing the target. No candidate code is executed.

A `review_only` row with `candidate: null` cannot enable a rule. Names
can be shadowed, iteration can have side effects and an inherited method
may already be efficient. Review the caller and profile real inputs.
A profile time on an expression belongs to the enclosing function. Do
not sum it across repeated leads. The [SageMath trial](examples/sage/README.md)
shows how to turn a lead into an independently tested counting model.

## Supported source shapes

The matcher uses a structural Python AST comparison, allowing local and
parameter renaming and an optional docstring. For built-in integer models
it also recognizes reversed comparisons, swapped addition/multiplication
operands, explicit zero-based unit ranges, simple accumulator assignment,
and lists in place of generators under sum. These normalizations are part
of the trusted frontend. It accepts plain synchronous
functions without defaults, decorators, closures, variadic or keyword-only
parameters. Templates describe the positional argument order. Globals such
as range, sum and itertools.combinations must have the expected identities.
Use plain built-in integers and stable lists or tuples of them. No bools,
floats, NumPy scalars, custom iterators or mutable inputs being edited
concurrently. No resource-exhaustion equivalence is claimed.

| Rule and Python templates | Verified computation | Guard beyond the type check |
|---|---|---|
| [affine](isc/rules/affine/source.py) | sum of a linear expression via a closed form | all integers, empty ranges included |
| [threshold](isc/rules/threshold/source.py) | first affine value at least the target, preserving the no-hit sentinel | positive slope |
| [pairs](isc/rules/pairs/source.py) | two sorted lists and one sweep, counting all qualifying pairs | all integer lists, duplicates included |
| [ranks](isc/rules/ranks/source.py) | exact rank-sum lower tail using row arrays | nonnegative dimensions and cutoff, bounded work |
| [rank_limit](isc/rules/rank_limit/source.py) | first cumulative count strictly above a budget by checked prediction or bisection | nonnegative dimensions and stop, bounded work |

The rank rules count subsets of a labelled range. The Mann–Whitney
interpretation assumes no ties. The dense rank guards use a two-million-cell
budget. The [cutoff worker](examples/guarded/CUTOFFS.md) can also answer
large requests with a short dimension of 2 through 8 using exact periodic
counts. Its precomputed constants depend only on dimension and confidence
level. They have separate limits from the per-batch sharing plan. Request
and result transport uses decimal integers, so interpreter digit limits
can also force fallback.

## Other techniques

`python -m isc catalog` lists the Python entry points with guides and five
drivers. For instance, `isc.technique("rank")(8, 10**9, 3000, native=True)`
uses the optimized native rank backend. `isc.technique("finite")` returns
compile_search. The range and native entries are methods whose first
argument is a search plan. Use the existing plan APIs for witnesses, batches,
incremental edits and hardware selection.

The library includes scalar projections, product cutoffs, parametric paths,
budget decisions, finite elimination, sparse tails, Boolean counting, exact
sums, connected coverage, word recovery, scans and recurrence families.
Use `isc.technique("weighted")` for [large weighted sums](finite/WEIGHTED.md)
and `isc.technique("rank_batch")` for [rank batches](finite/SUMS.md#shared-rank-queries).
See [the verification guide](VERIFICATION.md) and each backend's guide.
The [Boolean prototype](finite/CNF.md) has a separate interface because
it certifies an individual answer and predicate over a small domain.

## Add a plugin

Copy [the sum-of-squares example](examples/guarded/squares) to a trusted
directory. No registry edit is needed.

~~~sh
python -m isc check --plugin examples/guarded/squares --only squares
python -m isc scan --plugin examples/guarded/squares examples/guarded/squares/source.py
~~~

Pass `extra=['examples/guarded/squares']` to Suite. There are two cases.

* **New algorithm for a known problem.** Write
  `{"name":"new_sum","replaces":"affine"}` in plugin.json and provide only
  Rule.lean. The SDK keeps its existing Python templates and reference
  semantics. Replacing a rule is explicit and scoped to this suite. Start
  by copying the existing Rule.lean, then change the implementation and
  proof. This is the preferred interface for agent proposals.
* **New problem.** Supply plugin.json with a unique lowercase name, source.py
  containing one or more exact templates, Model.lean defining
  `reference : Request → Int`, and Rule.lean. Annotate each template
  parameter as int or list. All templates in this directory must denote
  the same function of the same ordered arguments. New templates and
  models expand the trusted boundary. Review the translation independently
  and add differential tests. An arbitrary helper call or new global
  requires extending the live binding checks before adoption.

A request is an array of integer lists. `arg r i` reads a scalar and
`vec r i` a list. Indices are zero-based. Rule.lean must provide

~~~lean
def guard (r : Request) : Bool := ...
def fast (r : Request) : Int := ...
theorem correct (r : Request) (h : guard r = true) :
    fast r = reference r := ...
~~~

Plugin metadata can specify `"api": 2`. Version 1 templates still work.
An optional [Check.lean](isc/rules/rank_limit/Check.lean) defines
`check : Request → Int → Option Int` and a theorem
`check_sound (r : Request) (x y : Int) (ok : check r x = some y) : y = reference r`.
Include all safety guards inside check. The builder checks an indexed
dispatch theorem for every such checker and enforces the same axiom policy.
[Bridge](isc/Bridge.lean) supplies guarded composition, fallback and
first-crossing lemmas. Authors still choose and connect the transformations explicitly.

The SDK generates and checks that the attempted result with the reference as
default equals the reference on every request. An individual worker request runs the guard and fast path. A declined request goes back to Python. Give the rule a source
citation and state all preconditions. A literature theorem must be expressed
in Lean and connected to this exact model. The current loader includes
Lean Std, local helper lemmas and the shared rank development where needed.
It accepts Lean fragments inside a generated namespace, without imports.
Other libraries, new input types or multiple outputs require extending
the builder or protocol. A theorem by itself does not supply an algorithm.

### Share work in a plugin

An optional [Share.lean](isc/rules/pairs/Share.lean) defines four names in
the same namespace as the rule. Provide `demand : Request → K × Nat` for
the key and width, `prepare : K → Nat → V` for the expensive computation
and `consume : Request → V → Int` for the final answer. Keys need
`BEq`, `Hashable` and `DecidableEq`. Use a meaningful width so the
planner can bound retained state. Prove

~~~lean
theorem consume_ok (r : Request) (h : guard r = true) (w : Nat)
    (hw : (demand r).2 ≤ w) :
    consume r (prepare (demand r).1 w) = fast r
~~~

The [planner](isc/Sharing.lean) groups requests and prepares the maximum
requested width once. Each read checks exact key equality and sufficient
width. The generated `shared_answers` theorem proves equality with the
independent dispatcher for any list of parsed calls. The receipt records
the shared files and proof. External plugins get their own families.
The two built-in rank rules share a common typed preparation. New
cross-plugin families require connecting the same builder in the generator.
The SDK does not infer arbitrary common expressions from Python.

## Trust and failure modes

Plugins can run Lean elaboration code and native code. Load only reviewed
local files. This is not a sandbox. The builder treats warnings as errors
and checks the final theorem's printed axioms against propext,
Classical.choice and Quot.sound. These checks catch ordinary proof mistakes.
They do not establish the safety of malicious build code. The templates,
AST matcher, mapping of Python operations to Lean, live bindings, wire
protocol, Lean kernel, compiler and runtime remain trusted. CPU and GPU
implementations in the expert catalog have their own assumptions. A proof
about an algebraic rule does not cover arbitrary Python, C++ or hardware.

## Composing verified Python transformations with PastaLean

The experimental [compose_route Lean tactic](examples/pastalean/python/compose) checks a proposed combination of functions against one reference. Supply the branch equivalence lemmas. It handles case analysis, rewriting, and linear integer preconditions. The [textwrap experiment](examples/pastalean/python/wrap) shows its use on a translated string kernel and benchmarks a guarded adapter against CPython and a pending patch. See the experiment for proof boundaries. These are offline development tools outside the installed Python runtime.

## Sparse rank aggregation

[Grouped sparse ranks](examples/sparse_ranks) provides an optional NumPy/Numba/SciPy kernel for repeated values. Import `grouped_ranks` from `isc.sparse_ranks` and pass a canonical CSR or CSC matrix with a two-dimensional boolean membership array (groups by rows). Use the existing implementation when the result is `None`. Otherwise the result is a pair of group rank sums (groups by columns) and per-column tie-correction coefficients. [Lean proofs](isc/SparseRanks.lean) cover the integer transformations and bounds. The Scanpy adapter is a version-specific experiment.
