# A verified long-word kernel for CPython textwrap

[Open issue 161977](https://github.com/python/cpython/issues/161977) reports quadratic time for one long word. [PR 161978](https://github.com/python/cpython/pull/161978) already addresses this more broadly inside the wrapper. This experiment independently specializes a smaller domain before the expensive word-splitting regex. OpenAI Codex wrote and tested the experiment. No upstream submission.

## Boundary of the result

* [adapter.py](adapter.py) accepts only default options, exact built-in strings and integers, positive widths shorter than the string, and at least 4,096 printable ASCII characters without spaces or hyphens. Other inputs go to the installed textwrap.wrap unchanged. The cutoff is a heuristic.
* By inspection, on this domain no tabs or whitespace need replacement, no hyphen or whitespace can split the word, no indentation or line cap applies, and no chunk can be stripped away. The standard wrapper repeatedly takes a width-sized piece and replaces the rest by its suffix. [kernel.py](kernel.py) expresses that behavior and an alternative that directly indexes the original string. These are extracted models. The full standard library and the eligibility test are outside Lean.
* [Slice.lean](Slice.lean) proves the actual PastaLean slice implementation reduces to list take/drop at the nonnegative offsets used here. [Proof.lean](Proof.lean) proves equality on positive widths by induction on the number of offsets, tracking the partial output and remaining suffix. The [composition tactic](../compose/Compose.lean) then checks the width guard and fallback on the translated functions. Lean checks equality of the generated models, not the transpiler, exceptions, CPython or runtime complexity. The Python adapter never invokes the kernel at nonpositive width.
* Slicing at offsets is standard. The tactic saves the branch proof. It neither discovers that optimization nor replaces the substantive string proof. For known fixed-width input, ordinary direct slicing already gives the same algorithm without the guard.

## Reproduce

Use the [PastaLean setup](../../README.md) and run `./check.sh /absolute/path/to/PastaLean`. For the independent Python comparison, use a Linux source checkout of CPython at `9cea54b851b3de3fdc6ab1204ee12cfcdea8e7d2`, built with `./configure --without-ensurepip CFLAGS=-O2 && make -j3`. Download [the candidate module](https://raw.githubusercontent.com/python/cpython/80c8c531c83299126ec446e72fdd2c6bcd3545bd/Lib/textwrap.py) separately. Inspect it before running. The script verifies both file digests and executes the candidate.

Run `./reproduce.sh /absolute/path/to/cpython /absolute/path/to/candidate.py`. The upstream suite rebinds the public wrap function in test_textwrap, leaving other APIs intact. Independent checks exercise short strings, the guard boundary, invalid widths and nondefault arguments. Timings measure the public call and result disposal, median of five rotating trials after checking equality. Synthetic input sizes follow the issue and PR. They do not establish typical application speedups.
