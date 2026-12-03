# The first counterexamples to all four readings of Graffiti.pc 66

**Abstract.** We determine the first counterexample order for each of the four readings of Graffiti.pc 66. The two floor readings first fail at orders 30 and 37, and 37 is the first order that admits a counterexample to all four. We independently recover the two known ceiling minima at order 10. Our lower bounds reduce the search to integer constraints on order, edge count and leaf count. A cycle-space deletion argument gives a bound on the induced forest number and identifies the structure at equality. The reduction and explicit witnesses admit a Lean replay.

For connected simple graphs, the minimum orders are as follows.

| How the complement’s even mode is chosen | Ceiling | Floor |
| --- | ---: | ---: |
| Most frequent among the even degrees | 10 | 30 |
| Even and most frequent among all degrees | 10 | 37 |

The minimum order for a single graph that refutes all four readings is **37**. In each mode definition ties go to the smallest even degree in the complement. When the second mode exists, it equals the first. A violation with the floor is also a violation with the ceiling whenever the mode is defined. Bhattacharjee established the order-10 ceiling minima by enumerating the connected graphs of smaller orders. [Bhattacharjee, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2610.00501v1)

## The 30- and 37-vertex witnesses

Take nine disjoint triangles in a path. In each triangle choose one port and join adjacent triangles by an edge between their ports. Add three leaves, attached to the first, fifth and ninth ports. Every induced forest contains at most two vertices from each triangle and at most three leaves. Taking the two non-ports of every triangle and all three leaves attains 21. The graph has 38 edges. The degree frequencies are three at 1, eighteen at 2, eight at 4 and one at 5. The even complement degrees are 28 (three occurrences) and 24 (one occurrence). Thus the first mode gives the floor bound `2 floor(28 × 30 / 76) = 22`.

For the second mode take twelve disjoint triangles and a hub, with one edge from the hub to each triangle. Again the two non-ports of each triangle, together with the hub, attain the clique upper bound of 25. This graph has 37 vertices and 48 edges. Degree 2 occurs 24 times, degree 3 occurs 12 times and degree 12 occurs once. The complement degree 34 is the unique mode and is even. The floor bound is `2 floor(34 × 37 / 96) = 26`.

## A cycle-rank inequality and its equality condition

Let `n` and `m` be the order and edge count, and let `μ = m − n + 1` be the cycle rank of a connected graph. Its induced forest number `f` satisfies

```text
f ≥ n − μ + max(0, ceil((3μ − n)/5)).
```

If `f = n − μ`, then its simple cycles are pairwise vertex-disjoint. In this case there are exactly `μ` such cycles and at least `3μ` nonleaves.

To prove this, consider the cycle space over the field of two elements. If two distinct simple cycles share a vertex, there is some common vertex at which their incident edge pairs differ. If the pairs agreed at every common vertex, following either cycle from any common vertex would stay on both cycles for its entire length, making the cycles equal. At a common vertex with different edge pairs, the restriction map from the cycle space to vectors on the incident edges has two distinct nonzero images. Their independence over the field of two elements means that deleting this vertex lowers the cycle rank by at least two. The kernel consists exactly of the cycle space of the graph after deletion. This argument also applies when the remaining graph is disconnected.

Keep deleting such vertices until the remaining simple cycles are pairwise vertex-disjoint. If there are `r` deletions and the total rank drop is `r + s`, then `0 ≤ r ≤ s`. The remaining cycles form an independent spanning set for the remaining cycle space, so there are `μ − r − s` of them. They use at least `3(μ − r − s)` of the `n − r` surviving vertices. Therefore `3μ − n ≤ 2r + 3s ≤ 5s`. Deleting one vertex per remaining cycle gives a forest of order `n − μ + s`, as claimed. If any two cycles in the original graph intersected, the first deletion would have produced `s ≥ 1`. This proves the equality condition.

## Excluding all smaller orders

Write `L(n,m)` for the maximum of the cycle-rank bound, `ceil(2n²/(n+2m))` and `ceil((8n−2m−2)/9)`. The middle bound follows by ordering vertices uniformly at random and keeping those with at most one earlier neighbor. The latest vertex of any induced cycle would have two earlier neighbors, so the selected graph is acyclic. Each vertex of degree `d ≥ 1` is selected with probability `2/(d + 1)`, and Jensen's inequality gives the stated bound. The last bound is Shi and Xu’s Theorem 1. [Large Induced Forests in Graphs](https://archive.ymsc.tsinghua.edu.cn/pacm_download/138/9019-Shi_et_al-2017-Journal_of_Graph_Theory.pdf#page=1)

If `d` is the original degree that gives the mode in the complement, the floor right-hand side is

```text
R(n,m,d) = 2 floor(n(n − 1 − d)/(2m)).
```

The parity of `d` equals that of `n − 1`. For odd `n`, connectivity implies `d ≥ 2`, so use `R(n,m,2)` as the upper bound. For even `n`, first use `R(n,m,3)` for all modes except `d = 1`. The expression decreases with `d`. At order two, the graph is a tree and the only actual complement degree is zero.

The case `d = 1` means leaves supply the mode. There must be at least two leaves. If there were exactly one, the handshaking lemma would supply another odd-degree vertex. The corresponding even complement degree would occur at least once and be smaller, defeating the degree from the single leaf on frequency or the tie-break. A tree has forest number `n`, while even the maximum possible complement degree `n − 2` gives `R < n` when `m = n − 1`. A connected graph other than a tree has at most `n − 2` leaves.

For each possible number `ℓ` of leaves, any one of the following three conditions excludes the candidate.

1. For the mode taken across all degrees, no degree can occur more than `ℓ` times. In the sorted list of positive degrees, the entry `dᵢ` at index `i` starting from zero satisfies `i + 1 ≤ ℓdᵢ`, since each of the degrees from `1` to `dᵢ` can occur at most `ℓ` times. Thus `dᵢ ≥ 1 + floor(i/ℓ)`. Writing `n = qℓ + t` with `0 ≤ t < ℓ` and summing in blocks of `ℓ` gives the lower bound `ℓq(q + 1)/2 + t(q + 1)` on the degree sum.
2. If `R(n,m,1) = n − μ + 1`, a violation requires `f = n − μ`. The equality condition proved above then gives `ℓ + 3μ ≤ n`.
3. Removing the original leaves leaves a connected graph of order `n − ℓ` and size `m − ℓ`. All original leaves can be added back to any induced forest of that smaller graph, giving `f ≥ ℓ + L(n − ℓ,m − ℓ)`.

The arithmetic ranges are `2 ≤ n ≤ 29` for the first mode and `2 ≤ n ≤ 36` for the second mode, and `n − 1 ≤ m ≤ n(n − 1)/2` for each order. The three tests above are applied when the leaf case survives `R(n,m,1) ≤ L(n,m)`. [Thresholds.lean](Thresholds.lean) checks both finite assertions in the Lean kernel.

## The ceiling minima

Replace the floor in `R` by a ceiling to obtain `C(n,m,d)`. For `2 ≤ n ≤ 9`, the same parity restriction bounds the nonleaf cases using `d = 2` at odd order and `d = 3` at even order. The finite check either proves `C ≤ L(n,m)` or verifies that `n = 9`, `m ≤ 26`, and `C(n,m,2) ≤ 4`. In those latter pairs `C(n,m,3) ≤ L(n,m)`, so only an actual degree-two vertex needs a further argument.

Let `v` be that vertex, with neighbors `a,b`. If the graph on the remaining eight vertices has no missing edge except possibly `ab`, then the original graph has at least 29 edges. Thus there is a nonadjacent pair `x,y` among those vertices with at least one endpoint outside `{a,b}`. Adjoin a third vertex `z` outside `{a,b,v,x,y}` to form a triple. It induces a forest since `xy` is missing. At most one vertex of the triple is a neighbor of `v`, so adjoining `v` yields an induced forest of order four.

When leaves give the mode, `n` is even, and at least two leaves occur. A tree has forest number `n` and `C(n,m,1) ≤ n`. In the cyclic case the core has at least three vertices, and the leaf peel gives the same forest bound as for the floor tests. For every candidate leaf count, the finite check either bounds `C(n,m,1)` by the forest after restoring the leaves, or shows that the core would have more edges than a complete graph on `n − ℓ` vertices. The check covers all orders through nine.

At order ten, use Bhattacharjee’s triangle and four-clique joined by one edge, together with three leaves attached to three distinct vertices of the four-clique, including the bridge endpoint. Its forest number is at most seven because the cliques each contribute at most two vertices. The graph has 13 edges and complement degree 8 is the unique mode, giving a ceiling bound of 8. [Bhattacharjee, Proposition 3.1](https://hexagonmath.org/pdf/2610.00501v1)

## Lean replay

Use Lean 4.32.2 and a Mathlib checkout at revision `905b95818eb32af7874a58b427f50c1711a5e96c` with its dependencies built or fetched. The script runs Lean with implicit variables disabled and warnings treated as errors, using a temporary directory for compiled modules.

```sh
bash replay-lean.sh /absolute/path/to/mathlib
python3 -B replay.py
```

[CycleDeletion.lean](CycleDeletion.lean) checks the binary cycle-space rank formula for any finite simple graph, the iterative deletion argument and the packing of the remaining cycles. It proves the sparse induced-forest inequality and the count of nonleaves at equality. It also checks connectivity after peeling the original leaves of a connected cyclic graph and acyclicity when adding leaves to an induced forest. [LeafCounts.lean](LeafCounts.lean) checks that the peel removes exactly one vertex and one edge per original leaf.

[RandomOrder.lean](RandomOrder.lean) checks the forest selection and exact inclusion fractions using permutations. Cauchy–Schwarz then gives the order-and-size bound. [ThresholdBridge.lean](ThresholdBridge.lean) combines the three forest bounds. [DegreeModes.lean](DegreeModes.lean) checks the one-leaf tie exclusion, and [FrequencyCap.lean](FrequencyCap.lean) proves the degree-sum bound by counting vertices below each degree cutoff.

[ShiXu.lean](ShiXu.lean) proves the component, bridge and degree-four-or-higher cases of the additive Shi–Xu inequality. [Subcubic.lean](Subcubic.lean) completes the induction with degree-two suppression, triangle deletion and cubic suppression. [FloorMinimum.lean](FloorMinimum.lean) and [CeilingMinimum.lean](CeilingMinimum.lean) turn the integer checks into graph theorems. [ExactMinima.lean](ExactMinima.lean) combines those theorems with explicit graphs on 10, 30 and 37 vertices. The Python replay independently checks graph data, the degree modes and the witness forest sizes.

Made by SLIME.
