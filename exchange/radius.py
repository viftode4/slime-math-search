"""Measure how many new values a strict improvement has to introduce."""
from witness import outputs


def search(limit, steps):
    layer = {frozenset({1})}
    shorter = {x: [] for x in range(2, limit+1)}
    for size in range(1, steps+1):
        next_layer = {}
        for old in layer:
            for goal in outputs(old, limit):
                values = old | {goal}
                next_layer.setdefault(values, set()).add(goal)
        for values in sorted(next_layer, key=lambda vs: sorted(vs)):
            for goal in sorted(next_layer[values]):
                alternatives = shorter[goal]
                if alternatives and all(len(a-values) >= 3 for a in alternatives):
                    return sorted(values), goal, min(sorted(a) for a in alternatives)
        for values, goals in next_layer.items():
            for goal in goals:
                shorter[goal].append(values)
        layer = next_layer


if __name__ == '__main__':
    for bound in range(7, 45):
        result = search(bound, 7)
        if result:
            print(bound, result)
            break
