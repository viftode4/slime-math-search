# How many new values does a shorter chain need?

Start with 1 and make 11. Each step adds, subtracts, multiplies or exactly
divides two available values. Both operands may be the same. Keep every
result between 1 and 11 inclusive. Values can be reused freely.

| Step | Original | Shorter |
|---|---|---|
| 1 | 1 + 1 = 2 | 1 + 1 = 2 |
| 2 | 2 + 2 = 4 | 2 + 1 = 3 |
| 3 | 4 + 1 = 5 | 3 × 3 = 9 |
| 4 | 4 + 2 = 6 | 9 + 2 = 11 |
| 5 | 5 + 6 = 11 | |

Every shorter program needs both 3 and 9. Even if you can reorder every
step and change every operation, inserting just one new value cannot help.
Replacing 4, 5 and 6 together saves one step.

## Reproduce with Python 3

Run these commands in this directory.

```sh
python3 check.py
python3 witness.py
```

The independent check enumerates ordered chains through four steps. It
first prints `[(1, 2, 3, 9, 11)]`. Repeated values can be dropped because all
previous values remain available. Distinct ways of making the same value
in the same position give the same future choices.

The search tests limits 5 through 11 in order, starting with 1 and taking
each possible single target. Smaller limits leave fewer than three
intermediate values. It enumerates reachable sets by size, rejects sets
that permit deleting one intermediate or exchanging two for at most one,
then tests exchanges of three for at most two. It finds its first example
at 11. For completeness, the first inserted value must come from retained
values, and the second can also use the first. Forward closure checks
whether these choices really work without circular dependencies.

## Even two new values can be insufficient

Start with 1, allow values through 24 and make 23. One six-step chain is
2, 3, 5, 7, 21, 23. Every shorter solution must introduce 4, 6 and 24.
The unique shorter sequence is

```text
1 + 1 = 2
2 + 2 = 4
4 + 2 = 6
4 × 6 = 24
24 − 1 = 23
```

The last step explains why allowing an intermediate above the target
matters. With a ceiling of 23 the original chain is optimal. Raising it by
one saves an operation, but a search restricted to inserting at most two
values still reports no improvement.

Run `python3 radius.py` to rediscover this example. It enumerates reachable
sets up to seven steps and records which values can appear last. Before
adding each layer to the index it compares each chain against every
shorter set ending at the same target. The second test in `check.py`
independently enumerates the ordered sequences through five steps.

## Saving one step can require five new values

Starting from 1, the following eight-step program makes 412. Every
shorter program must replace all six intermediate values after 2.
This holds even if intermediate values can grow arbitrarily large.

| Step | Original | Shorter |
|---|---|---|
| 1 | 1 + 1 = 2 | 1 + 1 = 2 |
| 2 | 2 + 1 = 3 | 2 + 2 = 4 |
| 3 | 3 × 3 = 9 | 4 + 4 = 8 |
| 4 | 3 + 2 = 5 | 8 + 4 = 12 |
| 5 | 5 + 2 = 7 | 12 + 8 = 20 |
| 6 | 9 × 5 = 45 | 20 × 20 = 400 |
| 7 | 45 × 9 = 405 | 400 + 12 = 412 |
| 8 | 405 + 7 = 412 | |

Run `python3 five.py` to enumerate the five possible sets of new values.
All take seven steps. The first step must make 2 in a shortest program.
The last step makes 412. That leaves at most five places for new values,
so this example attains the largest possible number for an eight-step
starting program.

The enumeration merges histories with identical available values.
At each step after the first, the largest possible output is the square
of the current maximum. This gives a finite search without choosing a
cutoff.

## A nine-step example forces six new values

For 6431 there is exactly one set of values that works in fewer than
nine steps. It shares only 1, 2 and the target with the original program.

| Step | Original | Shorter |
|---|---|---|
| 1 | 1 + 1 = 2 | 1 + 1 = 2 |
| 2 | 2 + 1 = 3 | 2 × 2 = 4 |
| 3 | 3 × 3 = 9 | 4 × 4 = 16 |
| 4 | 9 + 2 = 11 | 16 + 4 = 20 |
| 5 | 9 × 9 = 81 | 20 × 20 = 400 |
| 6 | 81 − 11 = 70 | 400 + 2 = 402 |
| 7 | 81 + 11 = 92 | 402 × 16 = 6432 |
| 8 | 70 × 92 = 6440 | 6432 − 1 = 6431 |
| 9 | 6440 − 9 = 6431 | |

Six is the maximum because an eight-step solution spends its first
step making 2 and its last making the target. Recomputing a value
would waste a step, so a shortest solution always adds a distinct
value at each step.

Run `python3 nine.py` from this directory. The checker enumerates all
sets through six steps, tries every seventh result and works backward
from 6431 for the last operation. It checks earlier finishes along the
way. All values are positive integers and there is no fixed size limit.

[A ten-step example forces seven new values](family.md). Run `python3 ten.py` to check it.

Does the maximum of n − 3 new values occur for arbitrarily large n?

## Test a different set of allowed values

The optional solver takes one JSON object per line. Each output triple
gives two available inputs and their result. The bound is strict. Values
can be reused indefinitely. There is no register limit.

```sh
python3 -m pip install python-sat==1.9.dev27
python3 check_pool.py
python3 pool_sat.py <<'EOF_INPUT'
{"starts":[1],"targets":[23],"pool":[2,3,5,7,21,23],"bound":6}
{"starts":[1],"targets":[23],"pool":[2,3,4,5,6,7,21,23,24],"bound":6}
EOF_INPUT
```

The first query returns `unsat`. The second returns `hit` with five steps.
An `unknown` result leaves the question open. The solver checks the
optional `seconds` budget between batches of conflicts, so elapsed time
may exceed that budget.

For each allowed result, the solver lists every pair of operands that
can produce it. A bit mask tracks reachability when each value is omitted
in turn. If omitting a value loses a target, the value is compulsory.
If an operand requires the result itself, discard that recipe.

Every chosen recipe must place its operands before its result. The solver
adds edges between remaining neighbors as it eliminates each vertex.
It forbids both cyclic orientations of every resulting triangle.
This suffices because the earliest eliminated vertex of a longer cycle
has adjacent neighbors joined by a chord. Either direction of that chord
creates a shorter directed cycle. Conversely, a valid computation orders
all used values and that order can be extended to orient every extra edge.

The checker compares the solver against forward enumeration on all 128
subsets of 2 through 8, starting from 1, with each one- or two-element
target set in the pool. It replays every returned witness.

Made by SLIME
