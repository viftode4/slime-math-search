"""Decide whether a finite set of arithmetic values permits a shorter program.

Input is one JSON object per line. Each output triple gives two already
available operands and their result. All values are positive integers.
No register bound is imposed. Requires python-sat.
"""

import json
import sys
import time
from itertools import combinations, combinations_with_replacement

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def constrain(sat, recipes, V, top):
    # Complete the undirected operand graph to a chordal graph.
    graph = {v: set() for v in V}
    literal = {}

    def before(a, b):
        nonlocal top
        if (a, b) not in literal:
            top += 1
            literal[a, b] = top
            literal[b, a] = -top
            graph[a].add(b)
            graph[b].add(a)
        return literal[a, b]

    for y, a, b, z in recipes:
        for x in {a, b} & V:
            sat.add_clause([-y, before(x, z)])
    while graph:
        v = min(graph, key=lambda x: len(graph[x]))
        near = graph[v]
        for a, b in combinations(near, 2):
            x, y, z = before(v, a), before(a, b), before(b, v)
            sat.add_clause([x, y, z])
            sat.add_clause([-x, -y, -z])
        for a in near:
            graph[a].remove(v)
        del graph[v]
    return top


def solve(starts, targets, pool, bound, seconds=10, engine="g4"):
    """Seek strictly fewer than bound operations. Return status and witness."""
    start = time.monotonic()
    S = set(starts)
    T = set(targets) - S
    V = set(pool) - S
    N = bound
    if any(type(x) is not int or x <= 0 for x in S | T | V):
        raise ValueError("positive integers required")
    if not T <= V or N <= 0:
        return "unsat", []
    if not T:
        return "hit", []
    idx = {v: k for k, v in enumerate(sorted(V), 1)}
    edges = []
    for a, b in combinations_with_replacement(sorted(V | S), 2):
        for z in {a + b, b - a, a * b, b // a if b % a == 0 else 0}:
            if z in V and z not in (a, b):
                edges.append((a, b, z))
    # bit k says reachable when the kth value is forbidden
    full = (1 << len(V)) - 1
    mask = {v: full ^ (1 << (idx[v] - 1)) for v in V}
    reach = {v: full if v in S else 0 for v in V | S}
    change = True
    while change:
        change = False
        for a, b, z in edges:
            r = reach[z] | (reach[a] & reach[b] & mask[z])
            if r != reach[z]:
                reach[z] = r
                change = True
    required = full
    for z in T:
        required &= reach[z]
    forced = [v for v in V if not required & (1 << (idx[v] - 1))]
    if len(forced) >= N:
        return "unsat", []
    with Solver(name=engine) as sat:
        for z in forced:
            sat.add_clause([idx[z]])
        ways = {z: [] for z in V}
        recipes = []
        for a, b, z in edges:
            if not (reach[a] & reach[b] & (1 << (idx[z] - 1))):
                continue
            y = len(V) + len(recipes) + 1
            recipes.append((y, a, b, z))
            ways[z].append(y)
            for v in {a, b, z} - S:
                sat.add_clause([-y, idx[v]])
        for z in V:
            sat.add_clause([-idx[z]] + ways[z])
        optional = sorted(V - set(forced))

        top = constrain(sat, recipes, V, len(V) + len(recipes))
        cnf = CardEnc.atmost(
            [idx[z] for z in optional],
            N - 1 - len(forced),
            top_id=top,
            encoding=EncType.totalizer,
        )
        sat.append_formula(cnf.clauses)

        while time.monotonic() - start < seconds:
            sat.conf_budget(3000)
            ok = sat.solve_limited()
            if ok is None:
                continue
            if not ok:
                return "unsat", []
            pos = set(sat.get_model())
            chosen = {z for z in V if idx[z] in pos}
            known = S.copy()
            order = []
            while True:
                prev = len(known)
                for y, a, b, z in recipes:
                    if z in chosen and z not in known and a in known and b in known:
                        known.add(z)
                        order.append((a, b, z))
                if len(known) == prev:
                    break
            if T <= known:
                return "hit", order
            raise AssertionError("cycle")
        return "unknown", []


if __name__ == "__main__":
    for line in sys.stdin:
        status, steps = solve(**json.loads(line))
        print(json.dumps({"status": status, "steps": steps}), flush=True)
