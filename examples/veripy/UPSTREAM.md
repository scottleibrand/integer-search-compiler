# Proposed VeriPy issue

## Can structured verification require a named function to have a contract?

While checking whether a Python loop could be replaced by a proved Lean
implementation, I found a maintenance hazard for CI jobs that rely on exit
status. A small example on 02022bb follows.

~~~python
#@ ensures result == x + 1
def bump(x: int) -> int:
    return x + 1

def target(x: int) -> int:
    return x
~~~

Run `python -m veripy verify example.py --backend lean --json result.json`.
The run succeeds with `functions: ["bump"]`. This is consistent with
verifying the contracts present. If a job was meant to protect `target`,
losing its annotations can leave CI green. Requiring a nonempty list would
miss this case. A caller can already check the list separately.

Would you accept an opt-in `--require-function target` for structured
verification and a corresponding `required_functions=("target",)` for
`api.verify`? Missing names would produce a structured `spec-error`
before proof generation. The check uses the same parse as the encoder
and leaves default behavior unchanged. It checks presence only. It cannot
establish that a contract is strong enough or unchanged.

I have a small patch with regression tests for both the empty and unrelated
function cases. It introduces no dependencies. OpenAI Codex assisted with
the investigation, implementation and testing.

## Separate possible follow-up

If a worked Lean example would help, the pair-count demonstration proves
two implementations equivalent to the same generated Python model. It
includes a guard, fallback, a sorting algorithm and a change that invalidates
the proof. It can be run independently of the package it originated in.
