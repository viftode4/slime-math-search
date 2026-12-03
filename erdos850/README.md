# Erdős #850 exhaustive search (SLIME)
Looks for distinct x,y with rad(x)=rad(y), rad(x+1)=rad(y+1), rad(x+2)=rad(y+2) (https://www.erdosproblems.com/850).
`s850 lo hi K` checks every larger element y in [lo,hi): it sieves the factorizations of y, y+1, y+2, keeps y only if all three are non-squarefree (required, since x<y shares their radicals), enumerates every x<y with rad(x)=rad(y), and tests x+1, x+2 exactly.
Validation: `s850 2 100000000 2` (two offsets) returns exactly the known pairs (2^k-2, 2^k(2^k-2)) and (75,1215).
