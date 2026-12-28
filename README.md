# Integer Search Compiler

[Agent SDK](SDK.md) · [Application trials](examples/sites/README.md) · [Measured tradeoffs](examples/guarded/README.md) · [Add a Lean plugin](SDK.md#add-a-plugin)

Compile a finite integer search from Python, find which inputs behave identically, and count or optimize without listing every assignment. Generate native CPU and GPU code for supported scan and recurrence loops.

Suppose you have 26 bus timetables and one trip price changes. Which schedules do you have to optimize again? For a restricted Python recurrence, the compiler can work out which input words each answer might depend on. In a [192-edit experiment](kernels/STREAMS.md) it recomputed one timetable per edit after the first frame. Median elapsed time on an Apple M1 Pro fell from 135 to 38 ms, including process startup and I/O. Building the executable took another 2.1 seconds.

When all the questions are available at once, [compile them together](finite/BATCH.md). The compiler recognized three groups of related radar searches and answered 163 questions in three passes. On the largest group, prepared execution took 4.66 ms for 78 answers versus 36.54 ms for repeated dense solves. First-time planning and compilation added 1.18 seconds. The compiler kept four other research workloads separate.

[Map decision ranges](PATHS.md) using exact affine inequalities. The approval budgeting model groups voters by balance and reuses price bounds to find every change in a funding slate.

[Exact product searches](PRODUCTS.md) accept fractions, stored binary floats, factored inputs and combinatorial expressions. For a binomial likelihood comparison the compiler locates a strict threshold across 832 million counts in two probes. A separate Lean proof checks every count through the boundary argument.

[Lean verification](VERIFICATION.md) covers mathematical transformations and checks concrete plans. The guide lists the assumptions for each solver and how to check your own searches.

## Count exact tails without enumerating the sample space

[Rank-test benchmarks](examples/exact_ranks/) cover SciPy and ASV, including an independently checked 1% threshold for eight ranks against a billion. [Dice examples](examples/dice/) show the same [range-sum compiler](finite/SUMS.md) on independent choices. For a single short tail, [count_box_le](finite/SUMS.md#a-single-ordered-sum-query) stops at the requested cutoff. [Lean checks the recurrence and truncation](finite/RankTail.lean). Use the exact-rank example for untied observations only.

## Quick start

Use Python 3.10+ and a C++20 compiler with unsigned 128-bit integer support. The core tests require no third-party Python packages or research data.

~~~sh
git clone https://github.com/scottleibrand/integer-search-compiler.git
cd integer-search-compiler
python3 -B standalone.py
~~~

[Compile a small example](kernels/FAMILIES.md) to select the five best rewards from each list of ten. The standalone suite also exercises a [real 65-bit squarefree search](loops/reproduce.md) using the [bundled CPU implementation](loops/route/low65.cpp) and [benchmark driver](loops/route/route.mm). Add `--lean /path/to/lean` for the standard-library models. Add `--mathlib /path/to/mathlib` for the remaining models. Use [check_lean.py](check_lean.py) to replay emitted certificates.

## Try a search without a native build

[Finite search examples and measurements](finite/README.md) · [Python examples](finite_demo.py) · [Period example](period_demo.py)

~~~sh
python3 -B finite_demo.py
python3 -B period_demo.py
~~~

For a chain of 96 decisions with three choices each, the planner finds the minimum, counts ties and recovers a witness using 858 join cells. On a real radar case it grouped 864,000 assignments into 175,616 classes and preserved the 164,966 optimal assignments. That saved time on the larger case and cost time on the smaller one. A separate whole-period counter computes the exact histogram for the bundled 249-prime filter using 17 states. [Lean checks the recurrence](finite/Coverage.lean).

## Reuse compiled layouts across Python processes

[Native sparse elimination and caching](finite/LAYOUTS.md) let a new Python process reuse the compiled code for an existing search layout. Run `python3 -B sparse_demo.py` twice. The 96-decision example uses 858 join cells and exact counts wider than 64 bits. On one M1 Pro the first answer took 1.82 seconds on a cold build and a median 160 ms in later processes. Full solves in the open session took about 43 microseconds each.

[Incremental sparse elimination](finite/INCREMENTAL.md) reuses solved tables when you edit scores or rebind constraints in an open session. Changing the last cost in the 96-decision example in that guide recomputes 12 of 858 cells. On seven research replays, reuse ranged from a wash on Aachen windows to a 4.22× speedup over full sparse solves for one radar case. The guide also compares the dense solver and a faster single pass when all radar row questions are known in advance.

## Reuse a compiled search across edits

[Compile a dense finite plan](finite/NATIVE.md) with `plan.native()` and change costs without rebuilding the program. The native runtime recomputes equivalent inputs, counts tied optima and returns the first witness in input order. For synthetic one-entry changes to the larger radar example, the median CPU edit and solve took 0.341 ms with grouping, 1.186 ms without it and 1.394 ms with the handwritten control. The initial native build cost 3.52 seconds on the test Mac. [Replay the comparisons](bench_native.py).

## CPU and GPU selection

The default suite detects usable Apple Metal support at build and run time. It runs the optimized CPU paths everywhere and adds Metal comparisons when available. The integrated route and recurrence engines use C++20 threads on Linux. Their GPU path uses Metal on Apple hardware. Use `--cpu-only` to exclude Metal at build time or `--metal` on the standalone suite to require it. [Backend checks and measurements](kernels/replays/README.md) cover automatic detection, hidden devices and portable CPU execution.

The separate [batch scan driver](loops/BATCH.md) detects CUDA, HIP, OpenCL or CPU at launch. The OpenCL kernel passed on Apple Silicon. CUDA and HIP launchers are experimental and still need hardware checks. These targets cover the divisibility scan only.

For a stream, `adaptive run 0` starts immediately on CPU with any applicable cache and loop optimizations. Use `adaptive run 24` with 24 separate training frames followed by the real inputs to choose among all eligible strategies. A backend that takes longer on the training set can be available without being selected.

## What you can compile

| Input | What the compiler does | Examples |
|---|---|---|
| Pure Python sums and predicates over finite domains | Extracts tables, groups equivalent values, counts, returns witnesses and solves min/max with ties | [Python and optional NumPy](finite/README.md) · [Dense CPU and Metal](finite/NATIVE.md) · [Native sparse elimination](finite/LAYOUTS.md) |
| Integer expressions with requested outputs | Tracks needed residues and capped prime exponents, then generates Python | [Scalar evaluator](views.py) |
| Prime-power divisibility loops | Builds residue tables, emits native filters or computes complete-period counts | [Search loop](loops/README.md) · [Comparison](loops/RESULTS.md) |
| Independent cases or a table of successive decisions | Emits CPU and Metal code, bounds previous-row storage and checks which cases can reuse an answer | [Four workloads](kernels/README.md) · [Benchmarks](kernels/RESULTS.md) |

[emit.py](emit.py) selects a loop or recurrence from a Python file. The [stream runtime](kernels/FAMILIES.md) can time candidate strategies on training inputs or start immediately on the CPU. Use trusted source and explicit input layouts. The compiler accepts a subset of Python. If it cannot establish the bounds for a family of inputs, it rejects that family.

The [certificate guide](VERIFICATION.md) explains the interval checks and cache hypotheses. The [executable tests](standalone.py) exercise the Python analysis, code generator and native runtime.

## Scalar projections

The caller declares what must be returned. The compiler starts at those outputs and walks backward through a pure expression tree. It generates Python straight-line code, shares repeated subexpressions and optionally caches results by the information demanded from each input. Run `python3 -B test.py` with Python 3.10 or later. No packages are required.

~~~python
from views import Program, Factored
f = Program([("vp", "x**5*y", 2, 32), ("mod", "(x+1)//7", 17)], cache=128)
print(f.inputs, f.needs, f.source)
print(f(Factored({2: 10**9, 3: 5}), 5))
~~~

The first output counts the factors of 2 up to a cap of 32, using that cap also for zero. It needs two capped exponents. The second needs x modulo 119. No integer with a billion bits is built. Factored inputs supply their prime identities as ordinary integers. This does not discover a factorization.

## Rules

* Sum, difference, product and nonnegative constant powers modulo m need only residues modulo m. Multiplication adds capped prime exponents. Raising to a power multiplies them with saturation. For addition, a capped exponent at p can instead be read from the residue modulo p^cap, since all divisibility tests up to the cap survive.
* For positive constant d, writing x=qdm+r, 0≤r<dm, shows floor(x/d) mod m = floor(r/d), including negative inputs. A bit mask with b significant bits needs only the low b bits. An absolute value can require the sign and requests an exact operand here.
* Combine multiple demands for one input by taking the least common multiple. A request for the full input takes precedence. Capped exponents can occupy independent fields of the cache key. An entry is reusable only for the compiled function that owns it.
* `specialize(queries,direct,samples)` tries direct, projected, and bounded-cache execution. It clears the cache before each timed pass, verifies the answers on the sample and returns the fastest candidate. Pass a trusted, pure reference function matching the specification. A sample cannot establish its equivalence. If the frontend rejects a construct, the wrapper keeps that function. It does not automatically extract code from arbitrary programs.

Supported expressions use x and y, integer literals, unary negation, +, -, *, nonnegative literal **, positive literal // and %, nonnegative literal &, and abs. Outputs are tuples of exact integers, residues or capped valuations. Powers and exact values can cost arbitrarily much. Restrict to trusted workloads. Prime validation is limited to primes up to 10^7, requested caps up to 1024. The scalar evaluator handles pure expressions with constant divisors. The loop and recurrence compilers handle the native targets separately.

## What the tests show

[One local run](results.txt) compared 9,282 integer results with direct evaluation, plus factored inputs, unhandled expressions and a billion-bit example. In a synthetic polynomial workload on 2,500 inputs of 2,048 bits, the projected calculation skipped the large intermediate. On a separate set of 5,000 inputs the handwritten modular calculation was faster than generated Python. The small retry workload used an entire congruence class with identical clues. Even with that much reuse, key construction was more expensive than direct evaluation. Training picked uncached projection for the powers and direct arithmetic for the small case. Compilation and training costs are excluded. No universal speedup is implied.

A future frontend could propagate demands across pure loop bodies to a fixed point. Mutation would require versioned keys or invalidation. Resource thresholds would prevent disproportionate moduli or expensive expansion.

## Verified arithmetic core

[Projection.lean](Projection.lean) proves that evaluation with sufficient input residues preserves the requested answers. Its expression language includes signed arithmetic, powers, positive constant floor division and remainder, absolute value and low-bit masks. It also treats capped prime exponents on products and powers with a separate zero convention. [Verify a scalar program](VERIFICATION.md) to check the input requirements and queries against the model.

An SDK could retain normal integer semantics as the default. Analyze the operations from each observable result backward, specialize only pure regions whose costs justify it, and emit an ordinary exact operation elsewhere. Branch tests also count as observations. Unknown inputs, changing divisors, unbounded products of demanded moduli, mutation, callbacks or a need to inspect every digit can eliminate the benefit. The optimal representation can depend on future inputs. An exhaustive strategy search or a proof of equivalence for arbitrary code is unnecessary to use the local rules. Measure at the boundary of the whole computation.

Closest precedents include [arithmetic congruence analysis](https://www.tandfonline.com/doi/abs/10.1080/00207168908803778), [LLVM bit tracking](https://www.llvm.org/docs/doxygen/ValueTracking_8cpp.html) and [PARI/GP's optional factorization input](https://pari.math.u-bordeaux.fr/dochtml/html/Arithmetic_functions.html).

## License and attribution

[MIT](LICENSE). Developed with OpenAI Codex. External research data and programs used for optional benchmark replays retain their own licenses.

[Candidate-dependent prime lists](loops/VARIABLE.md) · [Splitting large union counts](finite/README.md#keeping-an-exact-union-count-within-memory)
