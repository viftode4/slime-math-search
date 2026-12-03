"""Recompute the seven published order-10 witnesses and test a chain extension."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, floor

PUBLISHED = (
    "I?ACJ@PqW", "I?AACJafO", "I?AACIdu_", "I?AADJAfO",
    "I?AADHQbW", "I?ABAeKOw", "I?`CR@PoW",
)


def decode_graph6(code):
    order = ord(code[0]) - 63
    bits = "".join(f"{ord(char) - 63:06b}" for char in code[1:])
    pairs = ((left, right) for right in range(order) for left in range(right))
    return order, [pair for pair, bit in zip(pairs, bits) if bit == "1"]


def count_components(vertices, edges):
    components = {vertex: vertex for vertex in vertices}
    for left, right in edges:
        if left in components and right in components:
            old, new = components[right], components[left]
            for vertex, label in components.items():
                if label == old:
                    components[vertex] = new
    return len(set(components.values()))


def forest_number(order, edges):
    for size in range(order, 0, -1):
        for vertices in combinations(range(order), size):
            chosen = set(vertices)
            induced = [(a, b) for a, b in edges if a in chosen and b in chosen]
            if len(induced) == size - count_components(chosen, induced):
                return size
    raise AssertionError("expected a nonempty graph")


def modes_and_bounds(order, edges):
    degrees = Counter(endpoint for edge in edges for endpoint in edge)
    complement = Counter(order - 1 - degrees[vertex] for vertex in range(order))
    even = [degree for degree in complement if degree % 2 == 0]
    mode = min(even, key=lambda degree: (-complement[degree], degree))
    strict_mode_defined = complement[mode] == max(complement.values())
    ratio = Fraction(order * mode, 2 * len(edges))
    return mode, strict_mode_defined, 2 * ceil(ratio), 2 * floor(ratio)


def triangle_chain(count):
    triangles = [range(i, i + 3) for i in range(0, 3 * count, 3)]
    edges = [edge for triangle in triangles for edge in combinations(triangle, 2)]
    edges.extend((3 * i + 1, 3 * (i + 1)) for i in range(count - 1))
    return 3 * count, edges


def triangle_star(count):
    order = 3 * count + 1
    hub = order - 1
    triangles = [range(i, i + 3) for i in range(0, hub, 3)]
    edges = [edge for triangle in triangles for edge in combinations(triangle, 2)]
    edges.extend((hub, triangle.start) for triangle in triangles)
    return order, edges


def three_leaf_triangle_path():
    triangles = [range(i, i + 3) for i in range(0, 27, 3)]
    edges = [edge for triangle in triangles for edge in combinations(triangle, 2)]
    edges.extend((3 * i, 3 * (i + 1)) for i in range(8))
    edges.extend([(0, 27), (12, 28), (24, 29)])
    return 30, edges


def main():
    for index, code in enumerate(PUBLISHED):
        order, edges = decode_graph6(code)
        assert count_components(range(order), edges) == 1
        exact = forest_number(order, edges)
        mode, strict, upper, lower = modes_and_bounds(order, edges)
        assert (order, len(edges), exact, mode, strict, upper, lower) == (
            10, 13, 7, 8, index < 5, 8, 6)
        print(code, exact, mode, strict, upper, lower)

    for count in range(2, 101):
        order, edges = triangle_chain(count)
        assert count_components(range(order), edges) == 1
        # The disjoint triangles give an upper bound of 2*count. Deleting
        # each triangle's right port leaves exactly count disjoint edges.
        witness = {i for i in range(order) if i % 3 != 1}
        induced = [(a, b) for a, b in edges if a in witness and b in witness]
        assert len(witness) == 2 * count and len(induced) == count
        assert count_components(witness, induced) == count
        mode, strict, upper, lower = modes_and_bounds(order, edges)
        assert mode == order - (3 if count % 2 else 4)
        assert (upper > 2 * count) == (count >= (9 if count % 2 else 12))
        assert (lower > 2 * count) == (count >= (15 if count % 2 else 18))
        assert strict == (count == 3 or (count % 2 == 0 and count >= 4))
        if count in (9, 12, 15, 18):
            print(count, 2 * count, mode, strict, upper, lower)
    for count in (10, 12, 14):
        order, edges = triangle_star(count)
        assert count_components(range(order), edges) == 1
        # The hub plus the two non-ports of every triangle meet the clique bound.
        hub = order - 1
        witness = {hub} | {i for i in range(hub) if i % 3 != 0}
        induced = [(a, b) for a, b in edges if a in witness and b in witness]
        assert len(witness) == 2 * count + 1 and len(induced) == count
        assert count_components(witness, induced) == count + 1
        mode, strict, upper, lower = modes_and_bounds(order, edges)
        assert strict and mode == 3 * count - 2
        assert (lower > len(witness)) == (count >= 12)
        if count == 12:
            assert (order, len(edges), len(witness), mode, upper, lower) == (37, 48, 25, 34, 28, 26)
            print("triangle star:", order, len(edges), len(witness), mode, upper, lower)
    order, edges = three_leaf_triangle_path()
    assert count_components(range(order), edges) == 1
    witness = {27, 28, 29} | {i for i in range(27) if i % 3 != 0}
    induced = [(a, b) for a, b in edges if a in witness and b in witness]
    assert len(witness) == 21 and len(induced) == 9
    assert count_components(witness, induced) == 12
    assert (len(edges), modes_and_bounds(order, edges)) == (38, (28, False, 24, 22))
    print("three-leaf triangle path:", order, len(edges), len(witness), 28, 24, 22)
    print("Seven published witnesses, 99 chains, three stars and the three-leaf path checked.")


if __name__ == "__main__":
    main()
