# Graffiti.pc 66 exact thresholds

The first connected counterexamples have orders 10 and 10 for the ceiling readings, and 30 and 37 for the floor readings. A single graph first violates all four at order 37. [Proof and constructions](EXACT-THRESHOLDS.md)

[ExactMinima.lean](ExactMinima.lean) contains the kernel-checked minimum statements for the two choices of rounding and mode, as well as the simultaneous minimum. The graph arguments reduce the lower bounds to integer certificates in [Thresholds.lean](Thresholds.lean). The finite computations use `decide +kernel`. The graph proofs use Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Replay

Use Lean 4.32.2, Python 3 and a checkout of Mathlib with its compiled dependencies. From this directory, the following commands pin the Mathlib revision and run both checks. The Lean script builds the proof modules in a temporary directory, with `autoImplicit` disabled and warnings treated as errors.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout 905b95818eb32af7874a58b427f50c1711a5e96c
(cd mathlib4 && lake exe cache get)
bash replay-lean.sh "$PWD/mathlib4"
python3 -B replay.py
```

If you have the pinned Mathlib checkout already, pass its absolute path to `replay-lean.sh`. The last four Lean reports name `minimum_ceiling`, `minimum_even_floor`, `minimum_global_floor` and `minimum_simultaneous`.

The order-ten witness is Bhattacharjee’s construction. The floor witnesses and the cycle-space deletion proof were developed by SLIME. [Bhattacharjee’s preprint](https://hexagonmath.org/pdf/2610.00501v1)
