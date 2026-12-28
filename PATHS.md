# Mapping decisions over whole ranges

Use [parametric.py](parametric.py) to evaluate a decision program at one integer and derive the interval on which its result is supported by the same inequalities. The program must supply every relevant inequality. No monotonicity of the output is assumed. For example a project may win, lose and then win again at progressively higher budgets.

## Approval budgeting

[EqualShares](equal_shares.py) implements the approval version of the Method of Equal Shares with cost utilities, an equal initial budget per voter and positive integer costs. This is an opt-in model. Apply the actual jurisdiction's eligibility, completion and tie rules before drawing any conclusions about an election. The [reference implementation](https://equalshares.net/implementation/computation) exposes several distinct policies.

~~~python
from equal_shares import EqualShares

profile = EqualShares(3, {'A': 3, 'B': 2}, {'A': [0,1], 'B': [1,2]})
print(profile.fixed(4))
for segment in profile.paths(0, 6, record=True):
    print(segment.lo, segment.hi, segment.output)
print(list(profile.completed(0, 6)))
~~~

* Voters are numbered from zero. List each supporter at most once per project. Ties favor lower cost and then more approvals. Residual ties raise an error unless a final priority list is supplied as order. No random tie resolution is inferred.
* Input ranges are half-open. Output ranges are inclusive. The fixed-budget stage returns an ordered tuple. Its path intervals can be adjacent with identical winners. The completed stage merges adjacent identical ordered outcomes.
* Completed uses the website's Add1 settings with integral allowances and an exhaustive stop. Start with the actual budget. When some unselected project still fits, try the next whole unit of virtual credit per voter. Continue until nothing extra fits or the next slate would exceed the actual authorization. Require every project to have supporters and the actual budget to lie between zero and the cost of all projects. No comparison or greedy fill is applied.
* For small profiles an integer mask encodes a group of voters with an identical balance. At 8,192 voters the default switches to counts of supporters by group with a lookup per voter. That route reuses lower bounds on prices because balances can only decrease. Force either representation with sparse=True or sparse=False. The threshold is a heuristic.
* For one or a few policy choices a direct exact run with cached virtual budgets can be faster. Full maps become useful for finding every transition, checking sensitivity and answering large batches. The number of distinct paths may be large. No sublinear worst-case guarantee is implied.

## Why a path covers more than one input

Write each remaining balance as (aB+b)/D with integer coefficients and a common positive scale. A project of cost C must collect C from its supporters. At normalized price r, each pays the smaller of their remaining balance and Cr. More effective support means a smaller normalized price.

At the left endpoint, sort balances and find a partition into low balances and k remaining supporters who can afford the cap. The required cap in scaled units is R/k where R is CD minus the sum of the low balances in scaled units. For the chosen project, check both sides of the cap for every participating group. This makes the bound tight. Keep the same scale across all groups by multiplying D by k when charging the winner. All balances stay affine until a check changes.

For each challenger an arbitrary partition suffices. The low group can pay at most its entire balance, and the others can each pay at most the cap. The resulting price lower bound holds even if the challenger’s own partition later changes. A strictly positive shortfall with k = 0 proves unaffordability. Cross-multiply the remaining bounds to compare prices. Strict inequalities protect tie priority. Intersect the resulting integer half-lines to jump to the next unresolved input. This proof does not require all intermediate sort orders to be stable.

## Regular increments

Suppose a separate check has established that a process always continues before total T and stops throughout the possible landing region. The first step on a grid starting at O below T that reaches T has index floor((T−O−1)/step)+1. Group steps with equal quotients. Within each group the landing point is affine in the step. This works even if later parts of the process would resume or reverse.

~~~python
from parametric import first_hits
# Group all integer increments from 1 to 32,420 by the first landing window.
runs = list(first_hits(1069860, 1413668, 1419344, 32420))
assert len(runs) == 102
~~~

Here True means that the first hit is strictly below 1,419,344. The inputs are virtual totals. An increment of 3,242 gives one budget unit to each of 3,242 voters.

## Checking and limitations

Run python3 -B parametric_test.py. Use the versions in [VERIFICATION.md](VERIFICATION.md) for Lean. To replay a recorded segment independently, write segment.certificate() to a Lean file or pass it to check_lean.verify with the Mathlib option. The checker rejects an unrecorded segment. Large certificates can require substantial time.

[Parametric.lean](Parametric.lean) checks the affine interval rules, price and payment inequalities, price reuse, an Add1 stopping model, and the quotient grouping rule. Two case-specific implications take the observed fixed-budget results as hypotheses. Emitted certificates check the supplied arithmetic guards over integer intervals. Their validity does not establish that the ballots were parsed correctly, that the exporter provided all necessary guards, or that the outcome tags match the ballot data. Representation changes, tie handling and enumeration have independent executable tests.
