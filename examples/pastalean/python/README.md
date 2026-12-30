# Python-to-Python equivalence via PastaLean

Run `./check.sh /absolute/path/to/PastaLean` after the [parent setup](../README.md). Run sequentially because the translator loads Mathlib. OpenAI Codex implemented the experiment and proofs.

## Repeated rows

Concatenate [delayed.py](../../veripy/delayed.py) and [optimized.py](optimized.py). Both are translated in one pass, including the fallback call. [Guard.lean](Guard.lean) applies the existing inner and outer loop theorems unchanged, reuses the VeriPy sameRow proof and proves the Python uniformity scan for all lists. PairProof.python_ok has no input hypotheses. On a constant first list the Python replacement takes linear instead of quadratic time for equal-sized inputs. On mixed lists it pays one extra scan. This is the guarded implementation, not a Python translation of the sorted sweep.

The checker automatically regenerates each model, checks for drift, compiles the proof against the fresh output and checks standard axioms. Lean checks mathematical integers and lists. Python parsing, transpilation, runtime/library correspondence and actual execution remain trusted. No claim for subclasses with overloaded operators, concurrent mutation or resource exhaustion. The mathematical arguments are supplied separately, not inferred by the translator.
