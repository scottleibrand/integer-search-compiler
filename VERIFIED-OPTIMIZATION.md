# Where proof-carrying optimization can save work

Research note, December 2026. This is a design recommendation and an
experiment with two existing solvers. There is no new deployment service.

**Invest first in keeping an application's acceptance condition stable as
algorithms change.** The valuable artifact is the checked connection between
what callers need and what a replacement actually does. Future agents can
supply entirely different algorithms, data layouts and cost models. A better
proof agent should also be able to discharge more cases of the same condition.

## What to reuse

| Existing work | Implication |
|---|---|
| [Aqueduct](https://arxiv.org/abs/2610.30188) reports 92 proved rewrites improving 47 of 51 scenarios on 17 migrated applications. The original-to-Lean migration is checked by differential testing. | General agent-driven Lean optimization is already viable. The initial connection to the real caller still needs evidence. |
| [VeriPy](https://www.astriolabs.com/index/veripy) models supported Python, generates guards and checks relational compatibility. Its authors distinguish executable guards from proofs and document trusted frontend assumptions. [PastaLean](https://arxiv.org/abs/2610.34205) translates Python ASTs deterministically. | Try existing frontends before building a Python semantics. Require a precise list of unsupported behavior and tested assumptions. |
| [PySem](https://arxiv.org/abs/2612.07467) reports local recertification over 41 interpreter changes. [CoreJIT](https://janvitek.org/pubs/popl21.pdf) verifies speculation and deoptimization. | Local proofs and fallback have prior art. Start with pure operations where a decline occurs before observable effects. |
| [Alive2](https://github.com/AliveToolkit/alive2) checks LLVM refinements with bounded reasoning. [VeriTile](https://arxiv.org/abs/2612.23724) models Triton kernels. [Doppio](https://leanprover.github.io/doppio/) explores agent optimization against a checker soundness property at assembly level. | Delegate specialized verification. State exactly which semantics, bounds and execution layer each proof covers. |
| [Certifying computations](https://arxiv.org/abs/1301.7462) formalizes witness checking. [LeanVIPR](https://hocdot.github.io/assets/papers/song2026leanvipr.pdf) implements it for mixed-integer optimization. | An untrusted solver may supply data to a proved checker. Prefer existing certificate formats when available. |
| [Lean proof validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) distinguishes proving a statement from checking that it is the intended one. | Use existing comparator and independent replay tools for unreviewed agent output. Do not let a candidate supply its own success criterion. |

These are overlapping capabilities, based on published descriptions. This
review does not establish uniqueness, adoption or interoperability.

## 1. Reuse the proof from the caller down to a replaceable operation

**First audience:** teams maintaining exact numerical routines with multiple
implementations, including our own Python wrappers. Start at one pure function.
Express what its callers observe, including cutoff equality, empty inputs,
order, duplicate requests and failures. A new worker proves that whenever it
accepts a request its answer satisfies this obligation. On decline, run the
existing implementation. A separate policy may choose among proved routes.

The [two independent solutions](examples/shift/README.md) already used one
specification. The [new replay](examples/shift/Reuse.lean) puts both unchanged
submissions in one Lean environment. It proves that they agree on all
natural inputs, any per-batch selector preserves the application's interval
results, and a third partial solver can be added by proving only its accepted
cases. It also proves that raising a particular budget by one changes the
answer. Run with Lean 4.35.0 from the checkout.

~~~sh
bash examples/shift/reuse.sh
~~~

This is a feasibility check on reviewed local sources. Both agents were
given a precise specification. The replay does not prove the original R
implementation, Python bindings, or compilation, and namespace separation
does not isolate hostile code. No saving in maintenance effort has yet been
measured.

**Next test:** use an existing Python pair-count caller, where the
[expression translation](isc/pair_source.py) and counted-loop proof already
exist. Independently pin one caller-owned statement. Try VeriPy on its
original body. Require a candidate to prove a restricted fast path without
changing the caller's theorem. Replay a second, unrelated algorithm and a
caller revision, recording exactly what had to be reproved. A changed strict
comparison, stale dependency, and input outside the guard must fail closed.
If adapting the caller and maintaining the bridge costs as much as redoing
the whole proof, stop. If VeriPy already covers the workflow, use it.

## 2. Verify a shared computation once for many requests

The planner may infer an intermediate object that no caller requested.
Have the agent propose that object and a reconstruction plan. Check the
object once, validate each job's relation to it, and prove that the returned
answers are in caller order. Changing the proposer would require no new
proof. The [bridge](isc/Bridge.lean), [shared counts](isc/Multisets.lean)
and [rank interpolation](isc/RankExact.lean) give us unusual starting
material. A safe result checker places no trust in returned data. Executing
arbitrary proposer code still requires isolation.

**Next test:** attempt to reuse a checked table across successive edits
to a real inventory. Measure setup, transfer, checking, reconstruction,
misses and fallback against recomputing with the best trusted algorithm.
Corrupt the table, one edit and one output index independently. Recompute
on rejection. Favor a once-proved executable kernel if checking is expensive.
On [our existing letter workload](examples/multisets/README.md), checking
a delegated polynomial took 153.75 ms against 24.19 ms for shared prefixes.
The proposed design earns its complexity only if amortization or an explicit
assurance requirement changes that comparison.

## 3. Make proof coverage and invalidation visible to the caller

The [site receipts](isc/__init__.py) already check several identities.
[Planner receipts](isc/planner.py) fingerprint files but are not proof that
a measured Python or C++ route implements a theorem. For the first pilot,
record the exact statement, admitted input domain, source binding, selected
executable, toolchain and dependencies alongside tests and remaining trust.
Changing the policy among proved options should preserve the result proof.
Changing the caller's semantics must reopen it. Treat this as part of the
first integration, not an independent provenance platform.

## Investment rule

Use downstream elapsed time and work avoided on the next change as the
decision criteria. A fast component may leave the application unchanged.
The two agents took 59.24 and 24.63 ms on critical values but 112.96 and
111.12 ms on full interval batches. Neither an agent-proof benchmark nor
a growing library of hand-authored optimization recipes is required. Expand
only after a real caller can keep a guarantee through multiple replacements
with less total work than using its existing verifier directly.
