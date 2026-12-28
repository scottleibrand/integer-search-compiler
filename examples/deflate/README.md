# Can better block boundaries close lean-zip's gap to Zopfli?

**Keep the verified search as a reference. Do not ship this as a new compression level.**
[lean-zip #2701](https://github.com/kim-em/lean-zip/issues/2701) proposed exact splitting
after [the squeeze experiment](https://github.com/kim-em/lean-zip/pull/2729#issuecomment-4865136918).
This experiment holds the LZ77 parse fixed. It asks how much the **boundaries alone**
can improve the level-10 candidate.

## Experiment

The twelve individual [Silesia files](https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip)
total 211,938,580 bytes. All sizes are raw DEFLATE, excluding container overhead.
[Per-file results](results.csv) give compressed bytes and the estimated bit count
before padding. The ratio is the geometric mean of the twelve per-file fractions.
These are fresh measurements on [this pinned encoder](https://github.com/kim-em/lean-zip/tree/0ec87527f685364142e677fd0f1793ee2d92cbfc).

| Policy | Total bytes | Ratio |
| --- | ---: | ---: |
| Stock level 10 | 65,625,314 | 0.308738 |
| Existing adaptive vs fixed arbitration applied to the same level-10 tokens | 65,361,412 | 0.307680 |
| Verified grid with stock fallback | 65,337,210 | 0.307555 |
| Zopfli 0.4.3, 15 iterations | 64,713,006 | 0.303505 |

Zopfli won all 12 comparisons. Its output was 624,204 bytes smaller in total.
The grid closed 31.6% of the stock-to-Zopfli gap by total bytes.

Stock level 10 matched the fixed 8,192-token candidate on each file. The grid
won all 12 against stock and 8 against arbitration. Moving the existing
arbitration onto these tokens accounts for 263,902 of the 288,104 bytes
saved. The extra 24,202 bytes across the entire corpus cost additional search.
Arbitration is a controlled use of an upstream helper, separate from stock level 10.

[Four times finer spacing](fine.csv) saved a further 5,239 bytes in aggregate
on the three smallest files (xml, ooffice, reymont). The maximum span stayed
at 32,768 tokens. Those three still used 47,135 bytes more than Zopfli.
A smaller spacing could help, but these figures give little incentive to pursue it.

### Cost of choosing and emitting the blocks

[Raw timings](times.csv) give file, round, policy (0 fixed, 1 arbitration,
2 grid), output bytes and elapsed nanoseconds. The median milliseconds below
exclude round zero, rotate order over three measured rounds and reuse a single
parse per file. Linux x86-64, bundled Lean compiler with upstream LTO, shared
cloud CPU. These timings exclude parsing, the extra baseline run in the
guarded demonstration, and validation. They measure one stage only.

| File | Fixed | Arbitration | Grid |
| --- | ---: | ---: | ---: |
| xml | 59 | 139 | 155 |
| reymont | 198 | 453 | 485 |
| ooffice | 354 | 791 | 1,307 |

## Reusable SDK components

[Segment.lean](../../isc/Segment.lean) extends the SDK's Lean library.
Use `Segment.solve cost width n` with positive width. Vertices 0 through n
are candidate boundaries. Each step goes forward by 1 through width vertices.
The cost of an interval must be a function of its two endpoints in the given
instance. A solution stores endpoints in reverse order, including the last one.
There are at most n × width interval evaluations. Ties favor the earliest
predecessor. Costs use arbitrary-precision naturals.

`Segment.tiles` and `Segment.total` reuse summaries of adjacent chunks
whenever summarizing a concatenation equals merging the two summaries.
[Trial.lean](Trial.lean) uses lean-zip's packed histogram law, which corrects
for the extra end-of-block marker on each merge. Construct the tile table
**before** passing the price function to the solver. We checked the generated
C because returning a function from a let-bound expression caused Lean to
rebuild the whole table per edge. With alphabet size A and width w, the
current merge work is O(n w² A) in addition to Huffman construction and
initial token processing. This is a Lean API, with no automatic Python rewrite.

The main grid uses a tile of 4,096 tokens and width 8. The final tile can be
short. Every edge is priced by building the upstream dynamic tree, sizing its
header and adding the symbol cost and three block flags. All blocks share the
original history. This excludes other parses, off-grid boundaries, larger
blocks and alternative tree or block encodings. It establishes no global
DEFLATE optimum.

## Correctness and scope

- The SDK proves optimality over all admissible paths, summary reuse and a
  smaller-output guard using [Bridge.Step](../../isc/Bridge.lean).
- [Audit.lean](Audit.lean) proves cached interval prices equal direct recounts
  of the original level-10 tokens and that the recovered cuts minimize
  lean-zip's own `sharedPartitionBits` over that grid.
- `roundtrip` proves that the production Lean decoder recovers every input
  given sufficient output capacity. `no_regression` proves the guarded
  output is never larger than stock level 10. Empty input, zero step or
  width, and inputs over the parser's 64 MiB limit use stock. The size
  comparison uses emitted bytes even if the price model is inaccurate.
- [Axiom audit](axioms.txt) checks the SDK against the three standard Lean
  axioms. The adapter additionally inherits named native bit-vector decisions
  from the pinned upstream proofs. [check.py](check.py) checks their names
  against [upstream alone](Upstream.lean) and rejects admitted proofs.
  The compiled runtime, C primitives, benchmarks and Python harness remain
  outside the proof. Equality of predicted padded size to emitted length is
  checked experimentally. Each retained stream and Zopfli control was
  independently decoded with zlib.

## Reproduce

Use Linux, Git, elan, Python 3, curl and unzip. Run from an empty work
directory outside the SDK. The script copies the demo into an isolated
checkout with its own pinned Lean 4.38.0-rc2 toolchain. No corpus files
or binaries are committed.

```sh
demo=/absolute/path/to/integer-search-compiler/examples/deflate
bash "$demo/build.sh"
curl -fLsS https://sun.aei.polsl.pl/~sdeor/corpus/silesia.zip -o s.zip
echo '0626e25f45c0ffb5dc801f13b7c82a3b75743ba07e3a71835a41e3d9f63c77af  s.zip' | sha256sum -c -
unzip -q s.zip -d data
sha256sum -c "$demo/silesia.sha256"
python3 -m venv env
env/bin/pip install zopfli==0.4.3
env/bin/python "$demo/replay.py" > results.csv
env/bin/python "$demo/replay.py" fine > refinement.csv
zip/.lake/build/bin/timing data/xml data/reymont data/ooffice > times.csv
diff "$demo/results.csv" results.csv
diff "$demo/fine.csv" refinement.csv
```

OpenAI Codex designed the experiment, wrote the SDK extension, integration,
proofs and benchmark harness, and ran the checks. This independent experiment
uses lean-zip's existing encoder and proofs. No upstream endorsement is implied.
