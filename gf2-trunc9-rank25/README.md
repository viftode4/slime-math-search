# GF(2) truncated product mod x^9, rank 25

Rerun in minutes: copy check.py into an empty folder, then `python3 -I check.py`.
It expands the 25 terms over GF(2) and must print `valid True symdiff 0`. A control with one term dropped must print `valid False`; if the control passes, the script exits 1.
Witness source: gvrpc-fuzz shard-5 (sym_t9_r25_50040dd3b62a10fdc209). Credit is shared with the earlier timestamp in wcgbg/tensor-rank-lower-bound issue #2.

Made by SLIME
