# Four searches on an Apple M1 Pro

The largest improvement came from regularizing the CPU loop for a staged optimization. Independent, fairly uniform searches benefited most from Metal. The examples use [one compiler](compiler.py) with no dispatch on application name. Problem-specific input packing and the four short [loop descriptions](jobs.py) were written by hand.

## Final comparison

Medians in milliseconds over 36 rotating rounds with 10 scheduled CPU workers. Each row covers all candidates or all 26 optima. The hand column uses newly written C++ controls for the published Python algorithms, with identical packed inputs. For battery optimization it uses the tuned hand loop with matching row storage and a nonaliasing destination. The two battery rows compute the same answers.

| Workload | Answers | Hand CPU | Generated CPU | Generated Metal |
|---|---:|---:|---:|---:|
| Retry code assignments | 16,384 | 0.5914 | 0.6159 | 0.9190 |
| Radar, diagonal 0 | 316,368 | 0.4633 | 0.4564 | 0.4845 |
| Radar, diagonal 1 | 864,000 | 1.2065 | 1.1496 | 0.8516 |
| Timetable, code | 390,625 | 0.7778 | 0.8243 | 0.5441 |
| Timetable, table | 390,625 | 0.5098 | 0.5011 | 0.4395 |
| Battery, 350 rows | 26 | 2.0530 | 0.8173 | 4.5576 |
| Battery, 50 rows | 26 | 1.6748 | 0.4099 | 4.3395 |

[Final raw timings](final.txt) · [Separate battery check](noalias.txt) · [First trial](all.txt) · [Repeat](repeat.txt) · [Recompute tables](compare.py)

Across three complete trials Metal beat hand C++ by 1.29–1.48× on the larger radar case, 1.40–1.63× on the first timetable and 1.16–1.34× on the second. Metal lost on the smaller radar case, retry encoder and battery optimizer each time. Generated CPU timings for the independent scans were within about 10% of hand C++. Small differences are sensitive to scheduling.

The checked pass observed a maximum dependency lag of 49, reducing the battery table sevenfold from 11,475,100 to 1,639,300 words (43.77 to 6.25 MiB per table). The verification harness keeps other buffers, including a full reference. In the final 50-row comparison the plain generated CPU loop took 4.1611 ms. Splitting at charge thresholds and address saturation reduced it to 0.4099 ms. The tuned hand implementation also splits its loop. Generated CPU was 3.60× and 4.09× faster than that control in the two runs with explicit nonaliasing. Earlier runs without that hint gave 3.92× and 3.75×. These ratios compare specific implementations. The precise reason for the remaining gap with the tuned version has yet to be isolated.

## Scope of timing

CPU wall time includes worker dispatch and all case outputs. GPU time includes command encoding, dispatch, execution and waiting for completion. Both reuse resident input and allocated storage. Output checks run after timing. There is one warm-up per variant. Each round rotates the first variant. The final trial spent 1.44–2.20 seconds per host build, 71–105 ms per Metal setup, and 4–91 ms per checked preflight including reference checks. These costs, fixture preparation, code generation and Python verification are outside the table. A fresh input still needs validation. Repeating a deterministic search on unchanged data is a measurement device. For actual reuse one could simply cache those answers. A useful next step is validating a whole family of inputs cheaply enough to run new searches.

Raw time records list round, mode and milliseconds. Modes 0, 1 and 2 give the original C++ control, generated CPU and Metal. Battery mode 0 always stores all rows. Modes 3, 4 and 5 give the matching-depth C++ control, plain generated CPU and tuned matching-depth C++. The runner's default ratio compares with mode 0. The table here and compare.py use mode 5 for both battery rows. [Early scalar](run1.txt) and [first split-loop](segments.txt) experiments predate the full set of controls.

## Checks

The [fixture builder](fixtures.py) uses [pinned public source and data](https://github.com/scottleibrand/squarefree-remainders/tree/5f2c287da05faae72e0ac2b982b825dd97e15c3c/applications). Every timed pass checks each answer against an independently computed reference. The four algorithms account for 1,978,028 outputs counting the battery instances once.

* The retry verifier compares the first contradiction in phase order for every assignment of four messages to seven labels. All fail.
* Radar compares every score after a fixed offset to encode signed terms. The two families have 3,277 and 164,966 tight scores.
* Retiming checks every shift vector against the wait rules and the original survivor sets for both interpretations and their intersection.
* Battery runs compare every optimum with the published checker and recorded maximum. Preflight and warm-up also compare every retained table cell with the full hand-written table. The [independent regression](tests.txt) exercises a different recurrence on the CPU.

These are executable checks for the specified inputs. No formal equivalence proof or claim about arbitrary programs follows.

## Apple Clang replay of the GCC optimization

The [segmented emitter](segments.py) offsets the destination before indexing and hoists a broadcast-only value out of the fill loop. This helps GCC recognize unit stride. On the M1 Pro, Apple Clang 21 already vectorized all four updates in both versions. Keep the change for GCC. The Mac measurements show no consistent gain from this particular edit.

[Raw times and vectorizer diagnostics](apple-clang.txt) compare the old segmented emitter from 1a63d63 with the one in 28dad58, holding all other code at 28dad58. The 26 battery instances use 50 retained rows and ten workers. Each launch rotates six modes for 36 rounds. Launch order within pairs alternates. The following values are the generated CPU medians in milliseconds.

| Emitter | Pair 1 | Pair 2 | Pair 3 | Pair 4 | Median of medians |
|---|---:|---:|---:|---:|---:|
| Before | 0.447 | 0.384 | 0.544 | 0.437 | 0.442 |
| After | 0.365 | 0.427 | 0.446 | 0.450 | 0.437 |

The tuned hand-written control in the four newer runs took a median of 1.715 ms. Every launch checked the full output and retained table cells. The full-history pass inferred 50 rows from 350, and the CPU fallback passed with Metal disabled. The log includes the other five independent fixtures as smoke checks.

To repeat, use two clean checkouts of 28dad58 and replace only kernels/segments.py in the first with the contents of that file at 1a63d63. Run the following four times on each checkout, alternating which runs first. Use the [fixture instructions](README.md) for the public data repository.

~~~sh
python3 -B kernels/run.py --repo /path/to/squarefree-remainders --only charge --rounds 36 --workers 10
~~~
