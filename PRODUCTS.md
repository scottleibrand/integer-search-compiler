# Exact decisions from products and ratios

Use [ProductProgram](products.py) when a sign, strict cutoff or single final rounding matters. Examples include comparing likelihoods, ordering contingency tables with fixed margins, testing ratios against thresholds and evaluating compounded returns. It runs in Python with no numerical package dependency. Existing integer programs are unchanged.

## A cutoff where a logarithm misses by one

Suppose a binomial experiment has 832,498,445 trials. For which success counts is a success probability of 0.501 strictly more likely than 0.5? The binomial coefficient cancels. Both success and failure probabilities contribute to the ratio.

~~~python
from products import ProductProgram

p = ProductProgram('(501/500)**k * (499/500)**(n-k) - 1')
n = 832498445
r = p.search('k', 0, n+1, n=n)
assert r.positive == range(416665472, n+1)
assert p(n=n, k=416665471).sign() == -1
assert p(n=n, k=416665472).sign() == 1
~~~

At the first winning count, the exact likelihood ratio exceeds one by about 1.3 parts per trillion. On the test machine, binary64 evaluation of
`k*log1p(.002) + (n-k)*log1p(-.002)` gave zero. Solving the strict inequality analytically with these logs gave 416,665,473. This is a deliberately selected numerical stress case. The difference in likelihood is too small to support a practical inference about the two hypotheses.

[Likelihood.lean](Likelihood.lean) proves for **every** natural k through n that
`500^n < 501^k * 499^(n-k)` exactly when `416665472 ≤ k`. It starts with the original integer powers after clearing denominators. The proof bounds both adjacent products, proves the increasing order and applies a general boundary theorem. It avoids materializing integers about 7.46 billion bits long.

## Values, exact inputs and rounding

~~~python
from fractions import Fraction
from products import ProductProgram
from views import Factored

f = ProductProgram('factorial(n)*factorial(m)/(factorial(n-1)*factorial(m+1))')
assert f(n=10000, m=5000).exact() == Fraction(10000,5001)

g = ProductProgram('x * 10 - 1')
assert g(x=Fraction(1,10)).sign() == 0
assert g(x=0.1).exact() == Fraction(1,2**54)

h = ProductProgram('x / 2**n')
assert h(x=Factored({2:10**12,5:2}), n=10**12).exact() == 25
v = ProductProgram('(a/b)**b - 1')
print(v(a=10**12+1, b=10**12).rounded())
~~~

A float contributes its exact stored ratio. Use Fraction for an intended decimal input. Every operation has mathematical rational semantics. The float example deliberately differs from evaluating `0.1*10-1` in ordinary Python, which rounds the multiplication. Never substitute this for a program that requires intermediate IEEE rounding. On CPython the final conversion uses integer true division, with explicit overflow to signed infinity. Exact zero becomes +0.0. Tiny negative results can round to -0.0.

* A source is a signed sum of products, with multiplication, division and integer powers inside each product. Bases are positive integer literals or inputs, factorial(n) and comb(n,k). Supply positive built-in ints, finite positive floats, fractions.Fraction or views.Factored as inputs. Use unary minus on a term. A zero base, a decimal literal in source or division by a sum is outside this language.
* Indices and exponents allow integer inputs, integer literals, unary minus, addition, subtraction and multiplication. Require n ≥ 0 and 0 ≤ k ≤ n for comb. Bind every name, even in a cancelled term. Use only trusted programs and sizes.
* A bound plan provides `.exact()`, `.sign()`, `.rounded()` and `.decision()`. The latter returns the sign and the working precision in bits. Precision zero means the exact fallback was needed.
* `.search(name, start, stop, **fixed)` returns the positive indices in a nonempty half-open input range. The variable can only appear in affine integer exponents. A positive term grows by a fixed ratio per step. If all positive terms grow at least as fast as all negative terms, strict positivity persists forward. If all grow at most as fast, it persists backward. A rate between the two groups bounds both sums. Interleaved rates and nonlinear exponents are rejected. A two-term plan may try up to three nearby indices around a log estimate, using exact sign decisions. Every probe shrinks the bracket. Bisection finishes any remaining range. The result reports `.steps` for index probes, excluding growth comparisons, validation and certificate generation.

## How it works

The compiler emits a small evaluator for a checked syntax tree. It groups products using signed exponents. It extracts powers of two and accepts pre-factored coordinates. Other odd integer bases can stay composite. There is no general factorization step. A sweep over factorial endpoints replaces ratios by products over gaps. Wide binomial gaps can use math.comb. Subtracting the minimum exponent of each base across terms leaves integer products and one common positive rational. Sign queries discard the common factor.

Products are enclosed between two integer mantissas times a power of two with an unbounded exponent. Each multiplication and shift rounds outwards. The initial precision is 80 bits. Ambiguous results retry with at least 192 bits, allowing extra bits for large exponents. A small cache holds up to 4,096 power enclosures. A sign must follow from the whole interval. Rounding requires identical rounded endpoint encodings, including the sign of zero. Remaining uncertainty triggers exact integer arithmetic.

Costs depend on uncancelled sizes. Large factorial gaps, unrelated central binomials and ties between different bases can still require enormous integers. For example, 9^k and 3^(2k) use different bases. A huge unresolved tie can exhaust memory. Requesting an exact fraction also requires space for its numerator and denominator. The language does not provide general real exponents, transcendental functions, special floating-point values or a replacement for vectorized floating-point kernels.

## Replay

~~~sh
python3 -B products_test.py
python3 -B bench_products.py
python3 -B check_lean.py --lean /path/to/lean --mathlib /path/to/mathlib --examples
~~~

The benchmark uses SciPy when installed. The [verification guide](VERIFICATION.md) specifies the Lean and Mathlib pins. To check an individual bound plan or a search result, call `check_lean.verify(plan, lean=..., mathlib=...)`. A sign certificate embeds the two lists of residual integer products, including their exponents in binary. A search exports the growth comparisons and available neighboring decisions. The generic checker verifies these facts separately. It trusts input parsing, binding, normalization, the association of terms with probes and Python control flow. The standalone likelihood theorem also proves the final cutoff for its specific inputs.

[Products.lean](Products.lean) proves the algebraic rules, factorial gap and binomial identities, scaled integer enclosures, outward shifts, power ladders, sum comparisons, rate and threshold lemmas, quotient bounds for nonnegative magnitudes and stability under a monotone rounding function. The implementation of binary64 conversion, negative endpoint selection, generated Python, cost heuristics and hardware are outside those proofs. Large exact fallbacks or certificates can exceed Lean resource limits. Verification is optional and raises on failure.

## Measurements

One x86-64 Linux run with CPython 3.12.14, seed 185. Times in milliseconds are medians of five rotating rounds. Each compiled timing includes building the program once per batch, binding every input and computing the answers. The power cache starts empty each round. Inputs, independent answers, library import and proof checking are outside the timings.

| Task | Rows | Compiler | Direct exact Python | Faster controls |
|---|---:|---:|---:|---|
| Order two fixed-margin table probabilities | 96 | 4.370 | math.comb 883.473 | Adjacent ratio recurrence 0.148 |
| Compare two binomial likelihoods | 48 | 2.348 | Integer powers 1181.298 | Decimal at 50 digits 0.206, log1p 0.026 |
| Round compounded growth | 48 | 2.253 | Fraction 113.708 | Decimal at 50 digits 0.250 |
| Find a strict likelihood cutoff | 12 | 2.563 | Unexpanded | Analytic Decimal at 50 digits 0.359 |

The compiler recovered the algebraic shortcuts automatically. A specialist with a short recurrence should use it. For routine approximate calculations, conventional numerical methods were faster. Decimal agreed on these fixtures. The interval method adds a check for cases where a rounded approximation cannot decide an inequality.

* The 12 cutoff stress cases include near ties chosen with rational approximations to the analytic boundary. The direct double-precision log formula missed five cutoffs. Checked hints took two or three index probes each, versus 30 to 40 with bisection alone. Decimal references agreed at 50 and 120 digits. One cutoff has the independent end-to-end Lean proof above.
* The growth test computes (1+1/n)^n − 1. The expm1/log1p control differed in its last bits on 27 of the 48 exact tests. For 256 inputs near a trillion periods the compiler matched Decimal at both precisions and took 40.507 ms versus 3.519 ms at 50 digits. Agreement between Decimal precisions is a cross-check.
* An optional diagnostic orders 49 successive pairs near the mode of a symmetric hypergeometric distribution. With group sizes and draw count all n, the mass ratio for stepping from i to i+1 is ((n−i)/(i+1))², strictly below one for i ≥ n/2. At n = one billion SciPy 1.17.0 logpmf reversed six pairs and tied 34. Its pmf reversed eight. The interval compiler and the exact recurrence ordered every pair correctly. At n = one million all methods agreed. These synthetic comparisons isolate the order of individual masses near a flat peak. They do not measure full statistical tests.
