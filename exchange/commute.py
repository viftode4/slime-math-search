"""Increasing prefixes for cubing before or after a run of squares."""
from witness import outputs


def chains(prefix, remaining):
    if remaining == 0:
        yield prefix
        return
    m = prefix[-1]
    for x in outputs(set(prefix), m*m):
        if x > m:
            yield from chains(prefix + (x,), remaining - 1)


def check(limit):
    earlier = {1, 2}
    for d in range(2, limit + 1):
        bases = {}
        for p in chains((1, 2), d - 1):
            if p[-1] not in earlier:
                bases.setdefault(p[-1]**3, []).append(p)
        earlier.update(p[0][-1] for p in bases.values())
        count = 0
        for q in chains((1, 2), d):
            for p in bases.get(q[-1], ()):
                count += 1
                if set(p).isdisjoint(q[2:]):
                    print('candidate', p, q)
                    return
        print(d, len(bases), count, flush=True)


if __name__ == '__main__':
    check(7)
