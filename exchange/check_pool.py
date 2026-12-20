"""Cross-check every subset of 2 through 8 with one or two targets."""

from itertools import combinations

from pool_sat import solve


def outputs(a, b):
    return {
        a + b,
        a * b,
        abs(a - b),
        a // b if not a % b else 0,
        b // a if not b % a else 0,
    }


def reachable(pool):
    frontier = {frozenset({1})}
    while frontier:
        yield frontier
        frontier = {
            s | {z}
            for s in frontier
            for a in s
            for b in s
            for z in outputs(a, b) & (pool - s)
        }


def check():
    count = 0
    for mask in range(128):
        pool = {i + 2 for i in range(7) if mask >> i & 1}
        layers = list(reachable(pool))
        for size in (1, 2):
            for target in combinations(sorted(pool), size):
                t = set(target)
                best = next(
                    (k for k, layer in enumerate(layers) if any(t <= s for s in layer)),
                    None,
                )
                for bound in [best, best + 1] if best else [len(pool) + 1]:
                    status, steps = solve([1], t, pool, bound)
                    assert status == ("hit" if best and best < bound else "unsat")
                    if status == "hit":
                        seen = {1}
                        for a, b, z in steps:
                            assert a in seen and b in seen and z in outputs(a, b) & pool
                            seen.add(z)
                        assert t <= seen and len(steps) < bound
                    count += 1
    print(count, "checks passed")


if __name__ == "__main__":
    check()
