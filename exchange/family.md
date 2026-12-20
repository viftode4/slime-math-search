# Seven new values are necessary at ten steps

Every way to shorten the left column needs seven new values. Both
columns start at 1 and end at 3327916660110655488. Each step may add,
subtract, multiply or exactly divide any two available positive integers.
Reusing an operand is allowed. There is no upper bound on values.

| Step | Original | Shorter |
|---|---:|---:|
| 1 | 2 | 2 |
| 2 | 3 | 4 |
| 3 | 6 | 16 |
| 4 | 12 | 18 |
| 5 | 144 | 288 |
| 6 | 1728 | 5184 |
| 7 | 10368 | 1492992 |
| 8 | 17915904 | 2229025112064 |
| 9 | 185752092672 | 3327916660110655488 |
| 10 | 3327916660110655488 | |

The shorter column builds the cube of 1492992. There are two ways
to build its base from 18 and 288. The product (18 × 288) × 288
uses 5184, while 18 × (288 × 288) uses 82944. Those two choices
account for every shorter set of values.

## Recheck the claim

Run `python3 ten.py` in this directory with assertions enabled.
It checks each column and prints the two sets of seven new values.

A shortest program never repeats a value, so its first step makes 2.
From then on, if the largest available value is m, the next maximum
is at most m². Even addition respects this bound because m ≥ 2.
With r steps left, discard a branch only if m raised to 2^r falls
short of the target. The code computes the equivalent lower bound
on m by taking r successive square roots rounded up.

The search tries every distinct positive result at each step,
including results below the current maximum. It records early
finishes. For the last step it fixes one operand a and tests whether
the other is available. For target t the candidates are t−a, t+a,
a−t, ta and t/a when integral. These cover both orders of subtraction
and division. The two sets found each contain ten values including 1,
so both require nine steps. Only 1, 2 and the target occur on the left.
Seven is also the upper bound since the first and last steps are shared.

## What remains open

Does n − 3 occur for arbitrarily large n? Appending a square to both
columns fails immediately. The old target becomes a shared intermediate
and the shorter column still needs only seven new values. The interesting
feature here is that the left column reaches a cube without ever making
its cube root.

## Moving the cube past the squares

This construction fails for every tail length when both prefixes
increase strictly and the base takes at most seven steps.

* Build b in d steps, square k times, then cube by a square and a
  multiplication. This takes n = d + k + 2 steps.
* Build b³ in d + 1 steps, then square k times. This takes n − 1.

Both give the same target. If b has a shorter increasing program,
use it and copy the first tail. That saves at least one step and
retains the intermediate b. Otherwise run `python3 commute.py`.
It counts all pairs of increasing prefixes for which b first becomes
reachable in d increasing steps.

| d | Distinct new bases | Pairs | Pairs sharing only 1 and 2 |
|---:|---:|---:|---:|
| 2 | 2 | 0 | 0 |
| 3 | 5 | 0 | 0 |
| 4 | 16 | 0 | 0 |
| 5 | 63 | 0 | 0 |
| 6 | 331 | 30 | 0 |
| 7 | 2239 | 190 | 0 |

The recursion keeps every result above the current maximum m up
to m², which covers all increasing steps after 2. It indexes every
first-length prefix by the cube of its last value, then looks up
each possible second prefix by its last value. For d = 1, two steps
cannot reach 8. We take b > 1.

Thus in every case some shorter program shares at least one value
besides 1, 2 and the target. It needs at most n − 4 new values.
Allowing arbitrary shorter programs preserves this upper bound.
Prefixes with decreases remain open.

Made by SLIME
