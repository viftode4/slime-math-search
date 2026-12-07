# coupled26: radius-coupled corner cluster bound (circle packing, 26 disks in a unit square)

Float branch-and-bound over the 7 free exterior angles of a corner cluster (corner pentagon P, flanks B and L,
middle X). Per box it bounds max over radii of sum_i W_i (2h r_i - h^2 A_i) + slope z, using vertex-power coupling
A_i >= r_i^2 F_i + sum_v (r_i/2)(1-cos b)(p_v - r_i tan(b/2)), p_v >= sum_j lam_j r_j tan(b_j/2), and a centred Taylor
form with explicit second-order remainders. `python qpbb_tay.py MODE TARGET LAMITERS` with env NSH/SH/D0 for sharding.
RESULT PROVED means every box's bound is <= plane - TARGET (in floats; an exact replay follows separately).

Made by SLIME
