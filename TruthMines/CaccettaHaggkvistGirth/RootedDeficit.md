# A sharp target for deficient minimum-outdegree roots in four-cycle-free digraphs

**Draft. The full Caccetta–Häggkvist conjecture and the universal inequality below are not proved in Lean here.** The exact statement is the proposition `RootedFourCycleDeficitBound`. Its equality example and basic layer lemmas are separate from the open formalization of the lower bound.

Let a finite loopless digraph have directed girth at least five and underlying independence number at most three. Give every vertex a positive integer weight. Write w(X) for the weight of a vertex set, O(x) for the out-neighborhood, and A(x) for vertices at directed distance exactly two. Assume all out-neighborhoods have weight at least d. At one root a, suppose that w(O(a)) = d, that O(a) contains no independent triple, and that w(A(a)) = d − s with s > 0.

**Target: 5w(V) ≥ 20d + 16s.** Natural multiplicities include the ordinary unweighted case. No local independence condition is required at other vertices.

## Comparison to existing results

[Lichiardopol (2013)](https://doi.org/10.1016/j.disc.2013.03.019) proves the directed-girth conjecture for global independence number two. [Hompe (2020), Theorem 2.3](https://arxiv.org/abs/1908.02902) reaches global independence at most (k+1)/2; at k = 4 this still gives only two. Neither statement gives an order loss proportional to the strict second-layer deficit at a prescribed root in a graph of independence three. [Correia (2026)](https://www.tomdco.com/research/caccetta-haggkvist-triangles-033837) gives prescribed-root second-neighborhood factors for general and directed-triangle-free graphs, not the present order/deficit inequality. These comparisons do not establish priority.

## Proof strategy under formalization

Normalize d = 1 in the hand argument and write f = s/d, S = O(a), A = A(a). The following are proof obligations, not assumptions in the exported proposition.

1. Every vertex of S has internal output of weight at least f, since its whole row lies in S ∪ A. In a sinkless digraph of independence at most two and directed girth at least five, choose a directed five-cycle in a terminal strong component minimizing the sum, over all vertices, of the number of cycle inputs capped at two. A one-vertex exchange excludes a mixed vertex with two cycle inputs and one output. Following a path out of a pure receiving region excludes that region as well. Thus the five cycle vertices have disjoint internal out-neighborhoods. In particular 5f ≤ 1.
2. Write F for this cycle. Its five out-neighborhoods in S are disjoint packets; call the remainder D₀. For each c in A count its missing inputs from F. Let U consist of the vertices missing none, Y of those without a consecutive pair of misses, and B = A ∖ Y. Counting the five row incidences gives
   **w(U) ≥ w(D₀) + 4f + w(B) + w(vertices missing at least three inputs).**
   The vertices neutral to every member of F form a transitive clique C. Every S vertex reaches every Y vertex in at most two steps; an exterior sender outside S ∪ A ∪ C reaches each in at most three.
3. Split C after its last vertex p whose entire output lies in A ∪ C. Write Q for the suffix and z for its last vertex. All Y-outputs into C lie before or at the split. For each y in U, compare the four rows of a, y, p and z. Repeated outputs are charged to D₀, to B, or to vertices missing at least three cycle inputs. The required outcome is w(O(y) ∩ U) ≥ 4f − (w(V) − 4). This overlap estimate is the longest unformalized part. Assuming these rows disjoint would not prove it.
4. If 4f ≤ w(V) − 4 the target follows. Otherwise U has no sink; it has independence at most two because a is neutral to A. Apply the five-cycle exchange inside U to choose y with internal output at most w(U)/5. Return-path restrictions give O(p) = Q. If k is the first point of Q, its out-neighborhood is a transitive clique. Its last point, k, p and y have rows with union of weight at least four after accounting for possible overlap within Q. The union misses U ∖ O(y). Hence w(V) ≥ 4 + 4w(U)/5 ≥ 4 + 16f/5.

The layer-containment and disjoint-packet counts, the forced outputs of a single-input cycle vertex, and the strict decrease of the capped-input potential under the one-vertex exchange have Lean proofs. The identification of a clean terminal cycle and the later four-row overlap audit are not yet formalized. No independent audit of the entire hand argument is asserted.

## Equality configuration

Take five cyclic blocks J, S, U, P, Q. Completely join each block forward to the next and add no other inter-block arcs. Give the singleton blocks J, P, Q weights 25, 21, 25. Both S and U are directed five-cycles, with individual weights 5 and 4 respectively. Every outgoing weight is 25. At the vertex of J the strict second layer is U, of weight 20. The total is 116, and 5 × 116 = 20 × 25 + 16 × 5. The whole graph has independence three; S has independence two. Replacing each point by a transitive clique of the specified size gives a 116-vertex unweighted example, taking the last point of the root clique. The smaller weighted quotient, including its cycle and independence exclusions, is kernel-checked by `RootedDeficitWitness.equality_configuration`.
