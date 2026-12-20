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

## Detailed hand argument for the lower bound (not independently verified)

All weights in this section are divided by d. Denote the total weight by W and the deficit by f, so w(S) = 1 and w(A) = 1 − f. A *row* is a full out-neighborhood, of weight at least one. Two vertices are *neutral* when distinct and nonadjacent in both directions. Any nonempty closed walk of length at most four is forbidden, since it contains a directed cycle of no greater length.

### Five-cycle packing lemma

In a nonempty finite digraph H of independence at most two, girth at least five, and no sink, there is an induced directed cycle F of length five such that its five out-neighborhoods in H are pairwise disjoint. Choose a terminal strong component. Its shortest cycle is induced; any induced cycle of length at least six contains three independent points. It therefore has a directed five-cycle. Among the five-cycles of this component choose F minimizing the sum, over H, of the cycle input counts capped at two.

Write its order as u,v,c,e,t. There cannot be a point x with t,u → x → v. Such a point is distinct from all anchors and belongs to the component. Replacing u by x gives a five-cycle. For a target y newly reached by x but not by u, the path u → x → y shows u and y are neutral. Both c and e are neutral to u, so y is adjacent to each. Here y cannot equal c or e: x → c would close through c,e,t, and x → e through e,t. The path e → t → x → y forces e → y. Then c → e → y forces c → y. Thus the cap at y was already two. At x itself the count drops from two to one: v,c,e cannot send to x without closing a walk of length at most four through v. No other capped count increases.

Call a point a sender if it sends to an anchor. If a point b in the component is not a sender, take the first edge b′ → z from a nonsender to a sender along a path back to F. Rotate F so z → F₀. Neither F₀ nor F₁ can send to b′ (closing walks of lengths three and four); hence both are neutral to b′. Neutrality to another anchor would produce an independent triple, so F₂,F₃,F₄ all send to b′. Consequently z cannot send to F₂,F₃,F₄ by triangles, nor to F₁ (use F₁ → F₂ → b′ → z). Neither F₁ nor F₂ can send to z, because z → F₀. Thus z is neutral to F₁,F₂; it cannot equal either of them, by the induced cycle and z → F₀. The independence bound forces F₃,F₄ → z. This is exactly the excluded exchange pattern. Therefore every point of the component is a sender. A sender into F₀ can receive only from F₃,F₄, and cannot receive from both by the exchange. Outside the terminal component nobody receives an F input. This proves the packing lemma.

Index F cyclically, and set Pᵢ = O_H(Fᵢ), with Fᵢ₊₁ its anchor. Any nonanchor of Pᵢ receives a unique input Fᵢ and is neutral to Fᵢ₊₃,Fᵢ₊₄ by the cycle exclusions. It must send to Fᵢ₊₁,Fᵢ₊₂ by independence. Each Pᵢ is a transitive clique, its anchor last: all are neutral to Fᵢ₊₃. Adjacent packets join completely forward (they have a common neutral anchor, and the anchor of the first packet gives the direction). Nonconsecutive packets are neutral: a cross arc closes one of the two cyclic packet paths in at most four steps. Points outside all packets send to at least three anchors; their neutral anchors are a clique of size at most two. A useful consequence is that some row has weight at most w(H)/5 within H; if there is a sink this last conclusion also holds.

### Inputs missing from the first cycle

Every row based in S is contained in S ∪ A and has internal weight at least f. Apply the lemma to H = S. Write D₀ for the unpacketed part and d₀ for its weight. For c in A let m(c) count the omitted F inputs. Let U be m=0, let Y comprise the c whose missed indices contain no cyclically consecutive pair, and B = A ∖ Y. Write u = w(U), b = w(B), h = w({c : m(c) ≥ 3}). Summing the five row lower bounds and accounting for the disjoint packets gives

    Σ[c in A] m(c)w(c) ≤ 1 − d₀ − 5f.

The left side is at least 2b, and also at least w(A) − u + b + h. In particular

    2b ≤ 1 − d₀ − 5f,       u ≥ d₀ + 4f + b + h.

Let C be the set neutral to every anchor of F. It is a transitive clique: two neutral members together with an independent anchor pair would be independent four. It is disjoint from S. Define J outside S ∪ A ∪ C. A point of J receives no F input and sends to at least one anchor. This includes a. Any S vertex reaches any Y point in at most two steps: for a packet, use the two consecutive accessible anchors (allowing the start vertex itself), while an unpacketed vertex sends to an adjacent anchor pair. J reaches Y in at most three steps and U in at most two. Consequently every Y row lies in A ∪ C, as do all endpoints of two-step walks from U. Since w(A) < 1, a Y row hits C, and a U row hits a point of C whose own row lies in A ∪ C. Call such a C point safe.

Let p be the last safe point of C and z the last point of C; p precedes z because z cannot have an entire row inside A. Write P for the prefix through p, Q for the suffix after p. All Y outputs in C lie in P. Indeed if y ∈ Y sent to k ∈ Q, k could not send to S since S reaches y in at most two steps. Being unsafe, k would send to r ∈ J. Then r can send no F parent of y (four-cycle through y,k). Its F outputs lie in the missed indices of y, at most two. Hence r is neutral to an independent pair of anchors, making it comparable to every C point. Choose a U point and a safe target k₀ in its row. Since k₀ → k → r, we have k₀ → r. But r → Fᵢ → U-point → k₀ → r is forbidden. This proves the prefix assertion. Every Y vertex sends to P, so Q and Y are neutral; and each Q output into S belongs to S₀, the members of S with no output in Y.

The packet portion of S₀ is a transitive clique. Indeed two points there from nonadjacent packets have internal row weight at least 1−b each, so their internal overlap has weight at least 1−2b > d₀. In nonadjacent packets that overlap can lie only in D₀. If the packet portion is nonempty, let s* be its last element. Its row misses this whole portion, so w(S₀) ≤ d₀ + w(O(s*) ∩ A), with those A outputs in B. If there is no such point, w(S₀) ≤ d₀.

### Four-row overlap audit

Fix y ∈ U. The rows of a,y,p,z avoid U except for O(y); p cannot send to Y, since every Y point sends to the prefix through p. The a-row can meet only the z-row, within S₀. The y- and z-rows are disjoint: a shared A target of y would itself have to hit C, impossible for a target of the last C point. Any shared p,z target c must be in A and have m(c) ≥ 3. In fact, if c has at least three F parents, every S vertex can reach c in at most three steps (each packet vertex accesses three successive anchors in at most two steps; D₀ sends to three anchors). Thus c cannot send to S. It must have a target outside A; this cannot be in C because z → c and z is last. The target must be in J. It is neutral to an independent pair of F parents of c, and hence comparable to p. But it cannot send to p since p → c, and p is safe and cannot send to J, a contradiction.

A shared p,y target c must be in B. If m(c) = 2, its F inputs are all but a consecutive pair. Its row is in A ∪ C because y ∈ U, and it must send to k′ ∈ Q: a C target before or at p would close a short walk through p → c. Since k′ is unsafe, it sends to J or S. A J target r of k′ could only send to the two missed anchors, making it comparable to p; p cannot send to r by safety, and r → p would close p → c → k′ → r → p. So k′ sends to some s ∈ S₀. This s is not in D₀, since then its at least three anchor outputs meet the three parents of c. Thus s* exists and s = s* or s → s*. In either case s* cannot send to c. These shared targets with exactly two misses are therefore disjoint from O(s*) ∩ A. No target shared by p,y is also shared by p,z, since y,z have disjoint rows. It follows that the total repeated mass among the four rows is at most d₀+b+h. Thus

    w(O(y) ∩ U) ≥ 4 − W + u − (d₀+b+h) ≥ 4f − (W−4).

### Second cycle and terminal rows

If W−4 ≥ 4f, the desired inequality already holds. Otherwise the last display makes U sinkless. Its independence number is at most two because a is neutral to A. Let G be a packing cycle in U as above. Every q ∈ Q sends to a: q does not lie in S, is neutral to G, and, if also neutral to a, would make an independent four together with a and two members of G. Hence no A point can send to Q, since it is reachable from a in two steps. The safe point p is neutral to a and cannot send to G, so it receives at least three G inputs (any three neutral G vertices contain an independent pair). If p → c ∈ A, then no member of G can send to c: that would force c to send to a C point, and neither P (because p → c) nor Q is possible. Since c is neutral to a, it would have to send to at least three G vertices, including a parent of p, a triangle. Therefore O(p) = Q.

Every U point and every A child of a U point sends to P. For q ∈ Q every point t in O(q) is neutral to G: if t → g then g → P-point → q → t → g closes; if g → t, then t is in P or in A with an output to P, again impossible. The set neutral to G is a transitive clique. Let k be the first Q point, and let t be last in O(k). This transitive clique contains Q as well as the rows of k and z, and O(k) contains both Q ∖ {k} and the entire row of z, disjointly. Hence the weight of O(k) is at least 1+w(Q ∖ {k}).

Choose y on G with w(O(y) ∩ U) ≤ u/5, from the disjoint internal rows. The rows of p,k,t,y intersect only in Q ∖ {k} between p and k. In detail, t sends to no Q vertex or k-row vertex by its order. No target of y can be hit by k or t: each such target is in P or has an output to P, giving a return to k in at most two steps; k → t then also excludes an arc from t. None of p,k,t sends to U (for t use U → P-point → k → t). The row union thus weighs at least four and misses U ∖ O(y). Finally

    W ≥ 4 + 4u/5 ≥ 4 + 16f/5.

The unrestricted case where O(a) itself contains an independent triple is not covered.
