# Compiling a family of integer searches

[Measurements](STREAMS.md) · [Range analysis](bounds.py) · [Runtime](adaptive.mm) · [Lean proofs](Family.lean) · [Checked interval traces](../VERIFICATION.md)

A family specifies which input words can change and how far. The compiler follows all those possibilities through a restricted integer program. It derives a safe amount of history and an overestimate of the input addresses that each case may read. For each incoming frame the runtime checks the declared word bounds once. An unchanged set of relevant words lets it reuse the preceding answer, even if the rest of the input has changed.

## A self-contained example

From this directory, with Python 3.10+ and a C++20 compiler, run `python3 -B family_test.py`. It compiles [choose](family_test.py), which computes the best total reward of up to five of ten items. For 100 lists the compiler derives 100 disjoint input regions and two rows of history. The test checks the answer against sorting for every list, including repeated frames, a single edit and a wholesale change. It also checks truncated and out-of-range data and exercises conservative analysis failures.

To run your own stream from this directory, use a fresh output directory. The example below supplies one list per case and ten rewards per list.

~~~sh
python3 -c 'import json; print(json.dumps([[0, 1000]] * 1000))' > limits.json
python3 -B ../emit.py family_test.py out --function choose --cases 100 --words 1000 \
  --steps 11 --width 6 --bounds limits.json --cpu-only
python3 -c 'from array import array; import sys; array("I", list(range(1000))).tofile(sys.stdout.buffer)' > input.bin
out/adaptive run 0 < input.bin > answers.bin
python3 -c 'from array import array; print(array("I", open("answers.bin","rb").read())[:3])'
~~~

Expected first three answers are 35, 85 and 135. The output directory holds generated C++, Metal and a single executable containing its own shader and input checks. Omit `--cpu-only` to allow automatic Metal detection on a Mac. If a GPU command fails during normal operation, the runtime retries on CPU. Audits report dispatch failures. Set `ISC_WORKERS` to 1 through 64 to change the CPU worker limit. By default the runtime uses up to ten hardware threads. The [portable worker pool](../native.hpp) keeps threads alive between frames. Input and output frames are raw native-endian unsigned 32-bit words with no header. One entire input frame has `--words` words and its result has `--cases` words. Invalid frames abort before returning any result for the offending frame.

* `adaptive run 0` starts on the CPU without training. It uses segmented rows when available and reuses unchanged cases for a staged search with multiple cases. Every case is cold on the first frame.
* `adaptive run 24` consumes the first 24 frames as calibration data. **Only subsequent frames produce output.** Supply separate representative training data before the real stream. The runtime compares direct CPU, segmented CPU, case reuse and Metal where eligible. A candidate must improve the current median by more than 5% to replace it. Training includes a checked replay of the first frame. The chosen strategy stays fixed for this process. A change of workload can justify retraining.
* `adaptive full 0` recomputes every case on the optimized CPU path. It is a control for the incremental mode.
* `adaptive audit 24` compares each eligible strategy on every test frame with a checked scalar evaluation. It expects `expected.bin` for the first training frame in the working directory and writes diagnostic timings to stderr. It emits no answer stream.

## Safety and scope

The frontend accepts the [finite unsigned language](README.md). A JSON contract contains one inclusive [lower, upper] pair per input word. Abstract execution follows both branches when either is possible, unions ranges at joins, and unrolls loops with fixed endpoints. A guard can establish an order between two variables for subtraction. Reassignment invalidates the corresponding fact. A write to an uncertain local index conservatively combines the old and new bounds at each possible location. A non-singleton input address contributes every potentially read word to a case's dependencies.

Earlier-row reads must lie inside the computed history and within the column boundary. A row interval covers all its columns. The maximum lag L gives L+1 slots, including the destination. Cases of a staged program are analyzed individually. Independent maps are analyzed together as a single interval of case IDs and have no per-case cache. This distinction keeps compilation practical for millions of map inputs.

Compilation refuses any obligation it cannot discharge, including possible wraparound, invalid addresses, excessive shifts, zero division, unbounded loop endpoints or exhaustion of the analysis budget. The user can narrow a contract or use the original exhaustive checker. The analysis sometimes loses useful information. For example, it allows ten reward additions in the example even though at most five are possible. There is no inference of mathematical validity for the input data. An arithmetically safe timetable can still be operationally impossible.

[Lean 4.35.0](family-axioms.txt) checks the cache theorem for adaptive decision trees, distinctness of live circular slots, preservation of full table rows under the bounded-dependency hypothesis, and the per-step reward inequality for the 349-trip family. These results assume accurate dependency sets or value bounds as appropriate. The Python abstract interpreter, mapping from program to those hypotheses, code generator and native toolchains remain trusted. [Executable tests](family-tests.txt) exercise these components. This is a prototype for trusted program source and declared dimensions.
