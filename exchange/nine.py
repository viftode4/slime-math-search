"""Verify the maximum six-value exchange for a nine-step program."""
from math import isqrt
from five import verify
from witness import outputs


def finishes(values, t):
    # Invert the last operation with one known operand a.
    return any(a + t in values or abs(t - a) in values
               or t * a in values or (t % a == 0 and t // a in values)
               for a in values)


def supports(t):
    # After six steps, try every seventh result and invert the eighth.
    layer = {frozenset({1})}
    for _ in range(6):
        assert all(t not in v and not finishes(v, t) for v in layer)
        layer = {v | {x} for v in layer
                 for x in outputs(v, max(2, max(v)**2))}
    seen = set()
    for v in layer:
        assert not finishes(v, t)
        for x in outputs(v, max(v)**2):
            if x < isqrt(t) and max(v) < isqrt(t):
                continue
            w = v | {x}
            if finishes(w, t):
                seen.add(w)
    return seen


if __name__ == '__main__':
    original = verify([2, 3, 9, 11, 81, 70, 92, 6440, 6431])
    shorter = verify([2, 4, 16, 20, 400, 402, 6432, 6431])
    hits = supports(6431)
    assert shorter - {6431} in hits
    assert all(v & original == {1, 2} for v in hits)
    for v in sorted(hits, key=sorted):
        print(sorted(v - original))
    print(len(hits), "shorter sets")
