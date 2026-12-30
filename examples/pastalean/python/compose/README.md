# Composing guarded replacements

With the [PastaLean setup](../../README.md), run `./check.sh /path/to/PastaLean`. The inputs use the existing pair and Euler examples (see [provenance and MIT notice](../README.md)). OpenAI Codex implemented and checked these examples.

Give the Lean tactic a translated router and a list of trusted-by-review equivalence lemmas. It introduces the arguments, unfolds the router, splits the conditions, closes identity branches and rewrites other branches with side conditions discharged by omega. Lean must accept equality of the whole functions. Translation and Python runtime behavior remain outside the proof. It does not choose performance thresholds or prove Python guards free of exceptions.

* [routes.py](routes.py) selects the original, uniform scan or previously checked dispatcher. [Proof](PairRoute.lean).
* [numeric.py](numeric.py) selects a conditional formula, a repaired formula or the loop. Its cutoff of 100 implies the required nonnegativity automatically. [Proof](NumberRoute.lean).

Use total, pure functions with a common signature. Supply rewrite rules oriented toward the reference. The tactic is intended for finite if trees and linear integer conditions. Unproved leaves require additional lemmas.

[NumberRoute.lean](NumberRoute.lean) also uses the numeric equality twice in a Lean pipeline with no branches. A negative regression requires rejection of an unsafe cutoff of −2 and evaluates the counterexample. The same tactic checks the width-dependent [textwrap specialization](../wrap).
