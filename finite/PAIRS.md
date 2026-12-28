# Histograms from connected pairs

Use this method when each row offers alternative masks and each assignment's weight is the product of the chosen weights. It counts assignments by how many labels their union hits. It does not locate a first assignment or return a witness.

~~~python
from finite.coverage import union_histogram

rows = [{3:1, 4:1, 8:1}, {1:1, 6:1, 8:1}, {1:1, 2:1, 12:1}]
print(union_histogram(rows, 15))   # numbers hitting 0, 1, 2, 3, 4 labels
~~~

The inputs and output bins have the same meanings as in `union_counts`. The new function returns just the counts tuple. Use `method='auto'` (default), `'states'` for the witness-based algorithm or `'connected'` to require this specialization.

The planner recognizes two to four rows where the nonempty alternatives partition all valid labels into singletons and pairs of weight one. At least one pair occurs in each such row. There may also be any number of unit-weight all-singleton rows and arbitrary other core rows. Empty choices can have any positive weight or be absent. The core uses ordinary weighted union tables. The default 200,000 limit applies separately to the number of connected tuples and the number of core unions per part. With `max_parts` above one, fix a prefix of the cheapest core rows and stream the resulting parts through one shared table. Auto falls back to the state method when the pattern fails or a pair budget is exhausted. Large or dense cores can still be expensive. The mask limit remains 256 positions.

## Why disconnected combinations disappear

Fix one union of core choices. Let Tᵢ add label i to a union and let Dᵢ = I − Tᵢ act on functions of the union. These operators commute and Dᵢ² = Dᵢ. A choice of the pair {i,j} contributes

    Tᵢ Tⱼ = Tᵢ + Tⱼ − I + Dᵢ Dⱼ.

Thus a row of total weight q on k labels becomes a formal row of k singletons with empty weight q−k, plus a correction Dᵢ Dⱼ for every pair. A negative formal weight is allowed. Select corrections from some subset of the rows, one pair per selected row. A correction touching a label already in the core contributes zero. Otherwise, for r distinct touched labels, expanding the product of differences gives coefficients (−1)^j binomial(r,j) at j additional hits. The remaining formal rows see only the total h already hit. Each sends weight q−k+h to h and k−h to h+1.

Here is the saving. Give each row a different color. For a tuple of pairs let F(S) be Z raised to the number of distinct endpoints in colors S. For nonempty S, let i be its first color and define the correction K(S) by

    F(S) = sum over A ⊆ S containing i of K(A) F(S \ A),     F(∅) = 1.

The summand A=S determines K(S). When the pairs separate into two groups with disjoint endpoint sets, F factors across those groups on every subset. Then K(S)=0. To see why, expand F on the group containing i, and multiply by F on the other group. By induction all proper mixed K terms are zero. The displayed identity leaves zero for the full mixed term. Equivalently, independent components already entered through smaller corrections.

Sum the identity over all pair choices. For a fixed split A the two lists of choices are independent, so each product of sums is exact, even when labels overlap across the split. K only needs tuples connected by shared endpoints. The generator starts with single edges, attaches a new color at any occupied endpoint and deduplicates by the ordered tuple. Every connected tuple can be built in some such order. A bitset per label excludes all tuples touching that core label. The same expansion now reconstructs the sums of F for every subset of colors.

## Exact representation

All polynomial arithmetic uses Python integers evaluated at a power of two Z. The bound on a final coefficient is total core weight times the product of the numbers of pairs per row. Every row has at least one pair, so the bound also covers proper subsets. Choose Z strictly above that bound. Only the reconstructed nonnegative counts are decoded. Intermediate signed quantities are never treated as digits. This avoids both floating-point error and carry ambiguity.

[Lean checks](Pairs.lean) include the split identities and permutation symmetries through four colors, Cartesian product summation, the pair correction, commutation, idempotence, removal of occupied labels and digit extraction. They do not certify Python code, enumeration completeness or an entire numerical histogram. [Tests](../pair_test.py) compare against the original counter and direct enumeration, including repeated edges, cycles, noncontiguous labels, big weights and budget failure.
