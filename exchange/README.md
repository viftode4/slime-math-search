# A five-step chain that needs two new values to get shorter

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
prints `[(1, 2, 3, 9, 11)]`. Repeated values can be dropped because all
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

Made by SLIME
