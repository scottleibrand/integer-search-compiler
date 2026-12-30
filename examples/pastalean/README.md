# Counting pairs with PastaLean

How many pairs of positions satisfy `x + y + 7 ≤ limit`? The [original Python](../veripy/delayed.py) checks every pair. Sorting one list ascending and the other descending lets us count an entire remaining row or discard a column in a single step. Equal entries at different positions still count separately.

[Generated.lean](Generated.lean) is PastaLean's translation. [Proof.lean](Proof.lean) is appended to it. The proof reuses the sorting and sweep argument from [the VeriPy example](../veripy), then proves the inner and outer loop counts by induction with arbitrary starting accumulators. The final theorem `PairProof.sorted_ok` equates the optimized Lean function and the translated function for every pair of integer lists and every integer limit.

The VeriPy annotations survive as comments. The equivalence proof is written explicitly in Lean against PastaLean's generated `delayed`. PastaLean did not automatically synthesize this proof.

The theorem concerns the generated Lean semantics. It assumes the translator models the Python correctly. It does not verify CPython or a separate Python implementation of the sweep. OpenAI Codex wrote the port and proof and ran the checks.

## Replay

Use [PastaLean at 7152a4c](https://github.com/siddhartha-gadgil/PastaLean/tree/7152a4c2a3f7f14e247783480cb1b391dc457183) with its pinned Lean 4.37.0-rc2. From that checkout run:

```sh
lake exe cache get
lake build PastaLean Libraries TypeInfer
# In a fresh checkout, use the interpreter instead of a native backend build.
mkdir -p .lake/build/bin
printf '%s\n' '#!/bin/sh' 'exec lean --run py2lean.lean "$@"' > .lake/build/bin/py2lean
chmod +x .lake/build/bin/py2lean
uv sync
/path/to/integer-search-compiler/examples/pastalean/replay.sh "$PWD"
```

The script compares fresh translation output byte for byte, compiles the combined proof, checks the reported axioms and requires rejection of a deliberately wrong cutoff.
