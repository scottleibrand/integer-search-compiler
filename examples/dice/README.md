# One exact dice threshold, or a whole distribution?

A game designer may want the chance of reaching a threshold on independent fair rolls. [Integer Search Compiler](https://github.com/scottleibrand/integer-search-compiler) can answer that single question without constructing every outcome or even the entire histogram.

~~~python
from fractions import Fraction
from finite import compile_sum
roll = compile_sum([range(1, 7)] * 8)
print(Fraction(roll.total - roll.count_le(31), roll.total))  # 44363/186624
~~~

The [replay](replay.py) also sends an ordinary Python sum constraint through compile_search and checks that automatic selection agrees. It compares a textbook inclusion-exclusion formula, the new range compiler and [Icepool](https://github.com/HighDiceRoller/icepool) 2.2.2. Every fraction agrees exactly.

| Query | Icepool fresh die and sum | Cached die, repeat sum | Already have sum distribution | Compile and query | Reuse plan | Direct formula |
|---|---:|---:|---:|---:|---:|---:|
| 8d6 ≥ 32 | 586 µs | 93 µs | 4 µs | 17 µs | 3 µs | 3 µs |
| 40d6 ≥ 160 | 12,768 µs | 434 µs | 8 µs | 41 µs | 7 µs | 9 µs |
| 100d6 ≥ 400 | 84,923 µs | 1,030 µs | 12 µs | 135 µs | 66 µs | 60 µs |
| 10d20 ≥ 125 | 4,949 µs | 382 µs | 7 µs | 20 µs | 4 µs | 4 µs |

[Raw measurements](results.jsonl). Nine alternating rounds, median elapsed times, CPython 3.12.14 on shared Linux x86-64. No library imports are timed. Fresh uses a newly constructed fair die. Cached repeats the public n @ icepool.d(sides) expression. The retained-distribution control just queries the previously computed sum. The compiler timings use compile_sum directly.

**Decision.** This is useful for ad hoc thresholds and varied progressions. The direct formula for identical dice is already excellent, and reusing Icepool's distribution is often faster when it exists. The large fresh-call ratios do not support replacing a full dice engine. The experiment covers only independent uniform sums.

Run from the checkout with Icepool installed.

~~~sh
PYTHONPATH=. python3 -B examples/dice/replay.py
~~~
