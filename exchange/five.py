"""Enumerate every shorter support for 412 without a numerical cutoff."""
from witness import outputs


def verify(chain):
    values = {1}
    for x in chain:
        assert x in outputs(values, x)
        values.add(x)
    return values


def shorter(goal, steps):
    layer = {frozenset({1})}
    for depth in range(1, steps + 1):
        following = set()
        for values in layer:
            # From 1, the first step yields 2. Later steps at most square
            # the current maximum, since m + m <= m*m for m >= 2.
            bound = max(2, max(values)**2)
            for x in outputs(values, bound):
                if x == goal:
                    yield depth, values | {goal}
                elif depth < steps:
                    following.add(values | {x})
        layer = following


if __name__ == "__main__":
    original = verify([2, 3, 9, 5, 7, 45, 405, 412])
    improved = verify([2, 4, 8, 12, 20, 400, 412])
    hits = list(shorter(412, 7))
    assert (7, improved) in hits
    for depth, values in sorted(hits, key=lambda item: sorted(item[1])):
        print(depth, sorted(values - original))
    assert all(depth == 7 and len(values - original) == 5
               for depth, values in hits)
    print(len(hits), "shorter sets")
