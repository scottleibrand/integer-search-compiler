# One loop, three schedules on an Apple M1 Pro

On production job 0 of 512 for the 65-bit route A search, generated Metal with one thread per candidate took a median 10.415 seconds. The corresponding hand-written Metal took 10.052 seconds. That is 3.6% more time for the generated search. Compared with hand-written ten-worker CPU execution at the same cutoff, the generated Metal version took 39.1% less time, a 1.64× speedup. These results support using the compiler to obtain a competitive implementation of this search. They do not demonstrate a speed advantage over the best hand-written Metal.

## End-to-end wall time in seconds

| Implementation | Pass 1 | Pass 2 | Pass 3 | Median | Generated overhead versus corresponding median |
|---|---:|---:|---:|---:|---:|
| Hand-written CPU | 20.950 | 16.542 | 17.098 | **17.098** | |
| Generated CPU | 20.944 | 18.135 | 15.351 | **18.135** | +6.1% |
| Hand-written Metal, one thread per candidate | 12.642 | 10.052 | 9.786 | **10.052** | |
| Generated Metal, one thread per candidate | 15.295 | 10.415 | 9.993 | **10.415** | +3.6% |
| Hand-written Metal, lanes share a candidate | 15.123 | 9.873 | 10.623 | **10.623** | |
| Generated Metal, lanes share a candidate | 13.372 | 10.732 | 12.144 | **12.144** | +14.3% |

[First pass and full mask audits](production48.txt) · [Second and third passes](repeat48.txt) · [Reproduce the comparisons](reproduce.md). Run `python3 -B results.py` in this directory to regenerate the medians and paired ratios.

All modes used a cutoff of 48, the setting chosen in the earlier Metal experiment, and the same ten-worker host scheduler. The timed search includes generating candidates, handling long progressions, evaluating the filter, dispatch and synchronization, exact verification and merging the outputs. The generated path can also batch the all-position filter for long-row survivors. This compares working implementations, including that scheduling difference. It does not isolate the cost of generated instructions. The toolchain runs on this laptop were not isolated from all other activity. Three repeats on this one shard give limited precision. The CPU and shared-lane orderings changed between passes. The per-candidate Metal version was consistently fastest among the generated versions in the two repeat passes and was the slower generated Metal option on the first pass.

Code and table generation took 12–15 ms for this workload. The combined test executable took 2.13–2.86 s to compile. Pipeline compilation, shared device setup and table upload were excluded from the timing table. Setup ran in a shared process with previously used shaders. A fresh one-shot invocation can incur additional costs.

## What was verified

The [source loop](search.py) handles the prime-square filters at both sites. The host still performs CRT enumeration and exact finalist checking. The search processed 306,627 prime pairs, 73,590,480 assignments, and 11,724,521,019 progression positions per pass. Of these, 165,179,413 direct positions went through the candidate loop. The other progressions used the existing sieve before the second filter. All modes performed 512,619 final checks and returned the same empty result, matching the archived job.

All modes matched the original counters and sorted answers in every timed pass. Separate full-shard audits compared every generated CPU and Metal mask and decision with the original CPU algorithm. A [positive control](control.txt) recovered the known 15-failure center. [Five independent loop tests](tests.txt) compare the compiled code against exact Python calculations for 5,155 inputs per backend and exercise 12 rejected inputs or domains.

## How much does the second filter matter?

On the smaller [job 0 of 8,192](pilot48.txt), the medians of three rounds were as follows.

| Backend | Hand-written | Generated direct site only | Generated both sites |
|---|---:|---:|---:|
| CPU | 1.578 s | 1.492 s | 1.400 s |
| Metal, one thread per candidate | 1.008 s | 1.124 s | 1.020 s |
| Metal, lanes share a candidate | 1.025 s | 1.089 s | 1.045 s |

The generated implementations were faster at both sites together than with only the direct site compiled in this subset. CPU rankings differed from the full production job. Use the full-shard measurements for the primary comparison. For this workload, prefer the per-candidate schedule when generating a new Metal implementation. Keep the existing hand-written version as the speed baseline.
