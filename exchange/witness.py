"""Find a chain stuck under two deletions and one insertion."""
from itertools import combinations


def outputs(values, limit):
    out = set()
    for a in values:
        for b in values:
            out.update((a+b, a-b, a*b))
            if a % b == 0:
                out.add(a//b)
    return {x for x in out if 0 < x <= limit} - values


def reaches(allowed, goal, limit):
    seen = {1}
    while goal not in seen:
        new = outputs(seen, limit) & allowed
        if not new:
            return False
        seen.update(new)
    return True


def escapes(values, goal, count, limit):
    for drop in combinations(sorted(values - {1, goal}), count):
        kept = values.difference(drop)
        if reaches(kept, goal, limit):
            return drop, ()
        if count == 1:
            continue
        for x in sorted(outputs(kept, limit) - values):
            if reaches(kept | {x}, goal, limit):
                return drop, (x,)
            if count == 3:
                for y in sorted(outputs(kept | {x}, limit) - values):
                    if reaches(kept | {x,y}, goal, limit):
                        return drop, (x,y)


def find(limit):
    layer = {frozenset({1})}
    for size in range(1, limit):
        layer = {v | {x} for v in layer for x in outputs(v, limit)}
        if size < 4:
            continue
        for v in sorted(tuple(sorted(v)) for v in layer):
            for goal in v[1:]:
                if any(escapes(set(v), goal, k, limit) for k in (1, 2)):
                    continue
                move = escapes(set(v), goal, 3, limit)
                if move:
                    return v, goal, move


if __name__ == '__main__':
    for bound in range(5, 12):
        result = find(bound)
        if result:
            print(bound, result)
            break
