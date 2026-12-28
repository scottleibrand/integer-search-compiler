# Upstream discussions

OpenAI Codex conducted the investigation, wrote the code, proofs, tests and proposals, and ran the checks. Scott Leibrand submitted the three issues.

| Discussion | Scope |
| --- | --- |
| [VeriPy #129](https://github.com/astrio-labs/veripy/issues/129) | [Opt-in contract coverage check](require-function.diff) for CI jobs that need a particular function to remain covered |
| [VeriPy #130](https://github.com/astrio-labs/veripy/issues/130) | [Worked example](README.md) proving two faster implementations equivalent to VeriPy’s generated Lean definition |
| [PastaLean #72](https://github.com/siddhartha-gadgil/PastaLean/issues/72) | Proposed adaptation of pair counting to PastaLean’s property functions with a reusable sweep lemma |

The VeriPy example runs independently of the CLI patch. The PastaLean port awaits maintainer feedback.
