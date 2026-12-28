# Upstream proposals

OpenAI Codex conducted the investigation, wrote the implementation, proofs, tests and proposals, and ran the checks. Each link opens a draft. Check for existing issues before submitting.

## Could structured verification require a named function to have a contract?

[Prefill the issue in astrio-labs/veripy](https://github.com/astrio-labs/veripy/issues/new?title=Could%20structured%20verification%20require%20a%20named%20function%20to%20have%20a%20contract%3F&body=Would%20you%20welcome%20an%20opt-in%20%60--require-function%20target%60%20on%20%60veripy%20verify%20--json%60%20and%20a%20matching%20%60required_functions%3D%28%22target%22%2C%29%60%20argument%20to%20%60api.verify%60%3F%0A%0AA%20CI%20job%20protecting%20one%20function%20can%20stay%20green%20if%20its%20annotations%20disappear.%20For%20example%2C%20on%2002022bb%20with%20Lean%204.33.1%2C%20save%20the%20following%20as%20%60example.py%60.%0A%0A%60%60%60python%0A%23%40%20ensures%20result%20%3D%3D%20x%20%2B%201%0Adef%20bump%28x%3A%20int%29%20-%3E%20int%3A%0A%20%20%20%20return%20x%20%2B%201%0A%0Adef%20target%28x%3A%20int%29%20-%3E%20int%3A%0A%20%20%20%20return%20x%0A%60%60%60%0A%0ARunning%20%60python%20-m%20veripy%20verify%20example.py%20--backend%20lean%20--json%20result.json%60%20succeeds%20with%20%60%22functions%22%3A%20%5B%22bump%22%5D%60.%20That's%20consistent%20with%20checking%20the%20contracts%20present.%20A%20nonempty-list%20check%20misses%20the%20loss%20of%20coverage%20for%20%60target%60.%20Callers%20can%20inspect%20the%20JSON%20themselves%20today.%0A%0AThe%20%5Bproposed%20patch%5D%28https%3A%2F%2Fgithub.com%2Fscottleibrand%2Finteger-search-compiler%2Fblob%2Fdc4cee2f68835f87725f3edafac0fd2ed7cac997%2Fexamples%2Fveripy%2Frequire-function.diff%29%20checks%20the%20names%20against%20the%20same%20parse%20the%20encoder%20uses.%20A%20missing%20name%20produces%20a%20structured%20%60spec-error%60%20before%20invoking%20the%20prover.%20Existing%20defaults%20stay%20unchanged.%20It%20checks%20presence%20only%2C%20so%20callers%20still%20need%20to%20review%20changes%20to%20the%20actual%20contract.%0A%0AAll%20six%20new%20regression%20cases%20passed.%20Across%20the%20verification%2C%20API%2C%20CLI%20and%20Lean%20test%20directories%2C%20284%20tests%20passed%20and%2013%20were%20skipped.%20The%20patch%20adds%20no%20dependencies.%0A%0AOpenAI%20Codex%20conducted%20the%20investigation%2C%20wrote%20the%20patch%20and%20tests%2C%20ran%20the%20checks%2C%20and%20wrote%20this%20proposal%20at%20the%20account%20owner's%20request.)

Would you welcome an opt-in `--require-function target` on `veripy verify --json` and a matching `required_functions=("target",)` argument to `api.verify`?

A CI job protecting one function can stay green if its annotations disappear. For example, on 02022bb with Lean 4.33.1, save the following as `example.py`.

```python
#@ ensures result == x + 1
def bump(x: int) -> int:
    return x + 1

def target(x: int) -> int:
    return x
```

Running `python -m veripy verify example.py --backend lean --json result.json` succeeds with `"functions": ["bump"]`. That's consistent with checking the contracts present. A nonempty-list check misses the loss of coverage for `target`. Callers can inspect the JSON themselves today.

The [proposed patch](https://github.com/scottleibrand/integer-search-compiler/blob/dc4cee2f68835f87725f3edafac0fd2ed7cac997/examples/veripy/require-function.diff) checks the names against the same parse the encoder uses. A missing name produces a structured `spec-error` before invoking the prover. Existing defaults stay unchanged. It checks presence only, so callers still need to review changes to the actual contract.

All six new regression cases passed. Across the verification, API, CLI and Lean test directories, 284 tests passed and 13 were skipped. The patch adds no dependencies.

OpenAI Codex conducted the investigation, wrote the patch and tests, ran the checks, and wrote this proposal at the account owner's request.

## Would a worked Lean example proving two faster implementations be useful?

[Prefill the issue in astrio-labs/veripy](https://github.com/astrio-labs/veripy/issues/new?title=Would%20a%20worked%20Lean%20example%20proving%20two%20faster%20implementations%20be%20useful%3F&body=Would%20you%20welcome%20a%20standalone%20example%20showing%20how%20to%20check%20an%20optimization%20against%20VeriPy%E2%80%99s%20generated%20Lean%20definition%3F%0A%0A%5BThe%20working%20example%5D%28https%3A%2F%2Fgithub.com%2Fscottleibrand%2Finteger-search-compiler%2Ftree%2Fdc4cee2f68835f87725f3edafac0fd2ed7cac997%2Fexamples%2Fveripy%29%20uses%20stock%20VeriPy%20at%2002022bb%20and%20Lean%204.33.1.%20The%20Python%20loop%20counts%20pairs%20satisfying%20%60limit%20-%207%20%3E%3D%20y%20%2B%20x%60.%20One%20implementation%20counts%20a%20single%20row%20when%20all%20entries%20in%20the%20first%20list%20are%20equal%20and%20falls%20back%20to%20the%20generated%20function%20otherwise.%20A%20second%20sorts%20both%20lists%20and%20uses%20a%20two-pointer%20sweep.%0A%0AChanging%20%60%3E%3D%60%20to%20%60%3E%60%20breaks%20the%20original%20proof.%20Updating%20the%20bound%20repairs%20it%20without%20rewriting%20the%20sweep%20proof.%20That%20gives%20users%20a%20way%20to%20see%20which%20parts%20of%20the%20argument%20depend%20on%20their%20source%20code.%0A%0AThe%20proof%20covers%20the%20generated%20Lean%20model%20and%20trusts%20the%20Python%20translation.%20The%20example%20needs%20no%20SDK%20dependency.%20Would%20a%20smaller%20version%20with%20the%20annotated%20loop%2C%20Lean%20proofs%20and%20replay%20instructions%20fit%20your%20examples%3F%0A%0AOpenAI%20Codex%20designed%20and%20implemented%20the%20example%2C%20wrote%20the%20proofs%2C%20ran%20the%20checks%20and%20wrote%20this%20proposal%20at%20the%20account%20owner's%20request.)

Would you welcome a standalone example showing how to check an optimization against VeriPy’s generated Lean definition?

[The working example](https://github.com/scottleibrand/integer-search-compiler/tree/dc4cee2f68835f87725f3edafac0fd2ed7cac997/examples/veripy) uses stock VeriPy at 02022bb and Lean 4.33.1. The Python loop counts pairs satisfying `limit - 7 >= y + x`. One implementation counts a single row when all entries in the first list are equal and falls back to the generated function otherwise. A second sorts both lists and uses a two-pointer sweep.

Changing `>=` to `>` breaks the original proof. Updating the bound repairs it without rewriting the sweep proof. That gives users a way to see which parts of the argument depend on their source code.

The proof covers the generated Lean model and trusts the Python translation. The example needs no SDK dependency. Would a smaller version with the annotated loop, Lean proofs and replay instructions fit your examples?

OpenAI Codex designed and implemented the example, wrote the proofs, ran the checks and wrote this proposal at the account owner's request.

## Would a pair-count equivalence example fit PastaLean’s property functions?

[Prefill the issue in siddhartha-gadgil/PastaLean](https://github.com/siddhartha-gadgil/PastaLean/issues/new?title=Would%20a%20pair-count%20equivalence%20example%20fit%20PastaLean%E2%80%99s%20property%20functions%3F&body=Would%20you%20welcome%20a%20small%20example%20in%20the%20style%20of%20the%20max-subarray%20comparison%3F%20Given%20two%20lists%20of%20integers%20and%20a%20bound%2C%20count%20all%20cross-list%20pairs%20whose%20sum%20is%20at%20most%20the%20bound.%20A%20nested%20loop%20gives%20a%20readable%20reference.%20Sorting%20and%20moving%20two%20pointers%20avoids%20enumerating%20every%20pair.%0A%0AThe%20proposed%20contribution%20would%20pair%20a%20runnable%20equivalence%20property%20with%20a%20reusable%20Lean%20lemma%20for%20the%20sweep.%20Duplicates%20count%20by%20position.%20Empty%20lists%2C%20negative%20entries%20and%20sums%20exactly%20at%20the%20cutoff%20make%20useful%20tests.%20A%20strict%20comparison%20in%20one%20implementation%20would%20give%20%60pastalean%20refute%60%20a%20concrete%20error%20to%20catch.%0A%0A%5BAn%20earlier%20experiment%5D%28https%3A%2F%2Fgithub.com%2Fscottleibrand%2Finteger-search-compiler%2Ftree%2Fdc4cee2f68835f87725f3edafac0fd2ed7cac997%2Fexamples%2Fveripy%29%20proved%20the%20algorithm%20against%20VeriPy's%20emitted%20Lean%20definition.%20The%20PastaLean%20port%20is%20still%20a%20proposal.%20Would%20this%20be%20useful%20in%20your%20examples%2C%20and%20where%20would%20you%20prefer%20the%20supporting%20lemma%20to%20live%3F%0A%0AOpenAI%20Codex%20wrote%20the%20original%20example%20and%20proofs%2C%20ran%20the%20checks%20and%20wrote%20this%20proposal%20at%20the%20account%20owner's%20request.)

Would you welcome a small example in the style of the max-subarray comparison? Given two lists of integers and a bound, count all cross-list pairs whose sum is at most the bound. A nested loop gives a readable reference. Sorting and moving two pointers avoids enumerating every pair.

The proposed contribution would pair a runnable equivalence property with a reusable Lean lemma for the sweep. Duplicates count by position. Empty lists, negative entries and sums exactly at the cutoff make useful tests. A strict comparison in one implementation would give `pastalean refute` a concrete error to catch.

[An earlier experiment](https://github.com/scottleibrand/integer-search-compiler/tree/dc4cee2f68835f87725f3edafac0fd2ed7cac997/examples/veripy) proved the algorithm against VeriPy's emitted Lean definition. The PastaLean port is still a proposal. Would this be useful in your examples, and where would you prefer the supporting lemma to live?

OpenAI Codex wrote the original example and proofs, ran the checks and wrote this proposal at the account owner's request.
