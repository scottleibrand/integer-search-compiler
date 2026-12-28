# A modeled x86-64 carry scan

This research example stays out of production dispatch. It tests a small
part of the [word counter](../finite/Word.lean). When each nonnegative CDF
increment fits in 64 bits, the cumulative count can wrap at most once per
step. Count the descents in the low words and return the last word plus
the descent count times 2^64. Equality does not count as a descent.

[Carry.lean](Carry.lean) models the live register effects of the twelve
instructions, reads from a partial address-to-word map, short-circuiting
an empty buffer, the two branches, preserved registers and the return
pair RDX:RAX. Its machine theorem gives a terminating run with exactly
the length as its loop fuel, exact reconstructed sum, and the final
counter and pointer. The hypotheses require a valid, non-wrapping input
region, initial length, correct low residues and each increment below
2^64. A single increment equal to 2^64 is indistinguishable from zero
in this representation. The replay includes this negative example.

The layout proof checks the fixed encoding against a literal and the two
relative branch destinations. [replay.py](replay.py) compares that literal
with all 32 bytes at the loaded function address. The instruction mapping
and block semantics are a small handwritten model. This leaves x86 decoding,
host memory validity and endianness, ABI and loader behavior trusted. The
proof ends at ret. It does not formalize instruction fetching, faults,
concurrency, the caller or the full compiler. It does not prove the timing
controls or use an SMT solver.

Run on Linux x86-64 in the checkout root with GCC, Python and Lean 4.35.

~~~sh
python check_lean.py --lean "$(command -v lean)"
python pilot/replay.py
~~~

[Recorded comparison](results.json) uses 506 edge and seeded random
vectors and separately times prepared rows. The Lean control generates
the same successive residues in an Array of UInt64. Its initial word varies
from 0 to 127 to avoid hoisting, always below the first input word. Each
median covers nine groups of 128 scans. The C++ control uses the descent
loop from the native counter in isolation. The Lean control is a compiled
comparison implementation, separate from the proof interpreter.

| Words | Compiled Lean | Portable C++ | Modeled assembly |
|---:|---:|---:|---:|
| 256 | 3.86 µs | 0.163 µs | 0.209 µs |
| 4,096 | 57.8 µs | 1.69 µs | 1.80 µs |
| 65,536 | 1,076 µs | 24.6 µs | 27.0 µs |

The assembly loses to portable C++ even before the cost of separating a
fused scan. Retain the portable code.
