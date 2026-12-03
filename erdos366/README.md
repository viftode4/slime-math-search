# Erdős #366 exhaustive search (SLIME)
Is there n>0 with n 2-full (powerful) and n+1 3-full? Also reports consecutive 3-full pairs (variant).
`s366 L shard nshards` enumerates every 3-full m <= 10^L exactly once as a^3 b^4 c^5 (b,c squarefree, coprime) and tests m-1.
Powerful test: trial division by all primes <= N^(1/5); the cofactor then has all primes > N^(1/5) and is < N, so it is powerful iff it is a square or a cube.
Validation: reports m=8 and m=12167 (3-full m with m+1 powerful, the known pairs of the solved variant).
