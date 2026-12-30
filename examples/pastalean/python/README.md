# Python-to-Python equivalence via PastaLean

See [automatic composition](compose) for guarded and sequential rewrites and [CPython textwrap](wrap) for a measured specialization with a Lean-checked kernel.
Run `./check.sh /absolute/path/to/PastaLean` after the [parent setup](../README.md). Run sequentially because the translator loads Mathlib. OpenAI Codex implemented the experiment and proofs.

## Repeated rows

Concatenate [delayed.py](../../veripy/delayed.py), [optimized.py](optimized.py) and [dispatch.py](dispatch.py). All three are translated in one pass, including the fallback call. [Guard.lean](Guard.lean) applies the existing inner and outer loop theorems unchanged, reuses the VeriPy sameRow proof and proves the Python uniformity scan for all lists. PairProof.python_ok has no input hypotheses. On a constant first list the Python replacement takes linear instead of quadratic time for equal-sized inputs. On mixed lists it pays one extra scan. This is the guarded implementation, not a Python translation of the sorted sweep.

The checker automatically regenerates each model, checks for drift, compiles the proof against the fresh output and checks standard axioms. Lean checks mathematical integers and lists. Python parsing, transpilation, runtime/library correspondence and actual execution remain trusted. No claim for subclasses with overloaded operators, concurrent mutation or resource exhaustion. The mathematical arguments are supplied separately, not inferred by the translator.

## TheAlgorithms/Python, problem 6

[Upstream sources at 9059f70](https://github.com/TheAlgorithms/Python/tree/9059f70e80e3be3c987b9e7c20d63f5053b0d440/project_euler/problem_006) ([MIT notice](THEALGORITHMS-LICENSE)). Both algorithms already exist upstream. This is an educational example, not a production speedup claim.

Run `python3 extract.py /path/to/TheAlgorithms/Python | diff - Euler.py` with Python 3.12. Extraction checks both file hashes, isolates sol1 and sol2, renames solution, removes docstrings and the default argument (we always supply n), unparses the AST and adds a guarded replacement. The theorem covers explicit integer calls. The loop takes n iterations for positive n. The formula uses a fixed number of integer operations whose bit costs grow with n.

For nonnegative inputs the formula is correct. At −2 the loop gives 0 and the formula gives 2, outside the stated natural-number problem. The guarded version returns zero for negatives. [EulerProof.lean](EulerProof.lean) checks the counterexample and both the restricted and unconditional results. It proves the two running sums together by induction. The two polynomial induction steps use linear_combination, then omega handles division by constants. The checker is shared with the first experiment. Neither the uniformity invariant nor the pair lemmas apply to this recurrence.

## What can be automatic?

[Dispatch](dispatch.py) bypasses the scan for fewer than eight columns (a heuristic), empty input or mismatched endpoints. After proving python_ok once, a single simp only command proves dispatch_ok by rewriting optimized to delayed and collapsing identical branches. It does not have to prove the heuristic is a good predictor. Any new Python guard must still be safe to evaluate and have no observable effects. The endpoint reads here occur only on nonempty lists. Mixed lists with matching endpoints still pay for a scan.

Run `python3 bench.py` for [local results](results.txt), with five timed batches per case. Inputs are synthetic and the underlying Python loops are deliberately simple. At size 3,000 the uniform case fell from 486 ms to 207 microseconds. With mixed distinct inputs the dispatcher simply calls the original. Small differences there are timing noise. With 100,000 rows and one column the unconditional scan increased time from 10.2 to 12.9 ms. Dispatch avoided that scan. The Euler speedup is attributable to the existing upstream formula. Translation and Lean run offline and are excluded from the timings.
