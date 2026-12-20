"""Enumerate shortest supports from 1, without a size or ordering cutoff."""
from math import isqrt
from witness import outputs
from five import verify


def search(target, steps):
    minimum = [target]
    for _ in range(steps):
        minimum.append(1 + isqrt(minimum[-1] - 1))

    def visit(values, left):
        m = max(values)
        if m < minimum[left]:
            return
        if left == 1:
            if any(target - a in values or target + a in values
                   or a - target in values or target * a in values
                   or (target % a == 0 and target // a in values)
                   for a in values):
                yield values | {target}
            return
        for x in outputs(values, m*m):
            if x == target:
                yield values | {x}
            elif max(m, x) >= minimum[left-1]:
                yield from visit(values | {x}, left-1)

    yield from visit({1, 2}, steps-1)


if __name__ == "__main__":
    t = 3327916660110655488
    original = verify([2, 3, 6, 12, 144, 1728, 10368, 17915904,
                       185752092672, t])
    expected = {frozenset(verify([2, 4, 16, 18, 288, x, 1492992,
                                  2229025112064, t]))
                for x in (5184, 82944)}
    hits = {frozenset(v) for v in search(t, 9)}
    assert hits == expected
    for v in sorted(hits, key=sorted):
        assert v & original == {1, 2, t}
        print(sorted(v - original))
