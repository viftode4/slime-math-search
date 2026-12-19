"""Independent forward enumeration of all allowed chains for the example."""
from itertools import combinations_with_replacement


def chains(limit, steps):
    layer = {(1,)}
    for _ in range(steps):
        following = set()
        for seq in layer:
            for a, b in combinations_with_replacement(sorted(seq), 2):
                for z in (a+b, b-a, a*b, b//a if b % a == 0 else 0):
                    if 1 <= z <= limit and z not in seq:
                        following.add(seq + (z,))
        layer = following
        yield from sorted(layer)


original = (1, 2, 4, 5, 6, 11)
shorter = [s for s in chains(11, 4) if s[-1] == 11]
assert original in chains(11, 5)
assert (1, 2, 3, 9, 11) in shorter
assert min(len(set(s) - set(original)) for s in shorter) == 2
print(shorter)
