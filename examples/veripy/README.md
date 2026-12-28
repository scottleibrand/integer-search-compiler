# Checking two faster implementations against one VeriPy translation

[Annotated source](delayed.py) · [Lean proofs](delayed.proofs.lean) · [Audit](audit.json) · [Replay](replay.py) · [Independent CLI patch](require-function.diff) · [Upstream discussions](UPSTREAM.md)

OpenAI Codex conducted the investigation, implemented the example and patch, wrote the proofs and tests, and ran the checks.

## Result

**Stock [VeriPy at 02022bb](https://github.com/astrio-labs/veripy/tree/02022bb6db471998577fe79131f416c51c86bbb1)
verified both replacements.** This folder is self-contained. Neither VeriPy
nor the example needs to install the Integer Search Compiler. We used its
existing two-list sweep as one candidate algorithm. The proposed CLI change
is independent of the example. See the [upstream discussions](UPSTREAM.md) for maintainer feedback.

The [original delayed loop](../runtime/source.py) counts ordered pairs
with x + y ≤ limit − 7. Duplicates count. We added types, a postcondition
and loop invariants, and checked that the executable Python body has the
same AST. We first tried the adjacent `within` generator expression.
The typed expression with a contract was rejected by this version's
single-generator restriction. The annotated loop provides a supported
integration test. We did not extend the translator.

The Python postcondition alone only says the count is nonnegative.
A separate theorem `source` in the standard VeriPy Lean proof sidecar
proves the **exact** return value of the emitted `delayed` definition,
including the absence of an error in the model. Two implementations reuse it.

1. `guarded_ok` proves a linear shortcut for constant first lists. It
   checks the guard and counts one row, then multiplies by the length.
   Otherwise it calls the emitted original. An empty first list gives zero.
2. `sorted_ok` proves a sorting and two-pointer sweep for arbitrary lists.
   Adding this second implementation left the first proof and source
   unchanged. Both proofs equate the entire modeled result to `delayed`.

The sidecar explicitly asks Lean to print the axioms of all three theorems.
The [audit](audit.json) reports only propext and Quot.sound for these,
and also Classical.choice for the generated nonnegativity theorem. The
frontend, correspondence with CPython, toolchain, runtime and measurements
remain trusted or tested. No claim is made for arbitrary Python objects,
aliases with user-defined behavior, or concurrent mutation. The replacements
are Lean functions. No production Python call has been intercepted.

## What changed when the caller changed

Changing `>=` to `>` changes the answer on xs = ys = [0] with limit 7.
The nonnegativity claim remains true, but the exact proof fails at the
connection to the generated program. Applying [the small repair](strict.diff)
updates the translation proof and shifts the integer bound by one.
The sweep, proof of the sweep and constant-row lemma remain untouched.
This shows proof reuse for one revision. It does not measure maintenance
savings across projects.

## A separate contribution to VeriPy

A successful status can describe an empty set of contracts or only an
unrelated function. This is consistent with the existing annotated subset.
For a CI job protecting one particular function, simply checking for a
nonempty list is insufficient. A caller can already inspect the JSON
`functions` list. The optional [patch](require-function.diff) makes the
requirement part of structured verification, using the encoder's parse.

~~~sh
python3 -m veripy verify delayed.py --backend lean --json result.json --require-function delayed
~~~

Missing names trigger a structured spec-error and exit 2 before proof
generation. Existing callers retain their defaults. This checks presence
only. It does not pin the contract, reject weaker postconditions or validate
a missing sidecar. The replay separately requires the expected theorem
names and verdicts. The patch is Python infrastructure with regression
tests. The Lean theorems concern the example, not the CLI.

## Measured utility and limits

[Raw timings](results.json) on Linux x86-64 with Python 3.12.14 and Lean
4.33.1. The compiled executable contains VeriPy's emitted model and the
sidecar. Each trial uses two 2,048-element lists and includes the guard or
sorting work. Medians in milliseconds over seven shuffled rounds after
warmup. We also checked all three Lean routes against Python on 1,183 small
inputs with negatives, duplicates, empty lists and equality boundaries.

| Route | Constant first list | Mixed |
|---|---:|---:|
| Original Python loop | 197.17 | 184.75 |
| Python sort and bisect | 0.397 | 0.608 |
| Emitted Lean loop | 26.99 | 35.83 |
| Guarded shortcut or fallback | 0.104 | 32.95 |
| Lean sweep | 0.873 | 0.824 |
| Guarded including Python round trip | 1.351 | 34.21 |
| Sweep including Python round trip | 2.094 | 2.134 |

A [fresh stock replay](recheck.json) using the packaged command measured
29.90 ms for the Lean loop, 0.858 ms for the sweep and 0.848 ms for Python
bisect on the mixed inputs. That puts the sweep and bisect close together
before serialization. We retain both runs.

In the first run the sweep was about 43× faster than the emitted nested loop on mixed
inputs. Python bisect was faster than the sweep and also beat the shortcut
when serializing its arguments. This supports the verification example,
not a claim of superior Python application performance. The benchmark
excludes build cost and worker startup. Inputs are synthetic. The two
fallback timings exercise the same loop and vary with load.

## Reproduce

Use a fresh checkout and Python environment. VeriPy's [Lean instructions](https://github.com/astrio-labs/veripy/blob/02022bb6db471998577fe79131f416c51c86bbb1/docs/LEAN.md)
require Lean 4.33.1 on PATH. The identically named PyPI project is unrelated.
From this directory with Python 3.12 and Lean 4.33.1 active, run

~~~sh
demo=$PWD
work=$(mktemp -d)
git clone https://github.com/astrio-labs/veripy.git "$work/upstream"
git -C "$work/upstream" checkout 02022bb6db471998577fe79131f416c51c86bbb1
python3 -m pip install -e "$work/upstream" basedpyright==1.39.9 pytest hypothesis
python3 replay.py "$work/stock" --bench
git -C "$work/upstream" apply --check "$demo/require-function.diff"
git -C "$work/upstream" apply "$demo/require-function.diff"
python3 replay.py "$work/after" --patched
(cd "$work/upstream" && python3 -m pytest -q tests/verification tests/api tests/cli tests/lean)
~~~

Use output directories outside the checkout. The stale run is expected
to fail. The replay checks outcomes and Lean audit entries. The timing
driver compares results against the Python implementation. The patch is
based on MIT-licensed VeriPy, see [license](VERIPY-LICENSE).

The four upstream test directories above yielded 284 passed and 13 skipped
on the patched checkout. Only Lean was installed as an external prover.
All six new regression cases passed. Applying the patch to a fresh checkout
reproduced the tested diff exactly.
