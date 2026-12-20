# Sub-Double Edge Density and Sharpened `C₄`-Free Degeneracy Bounds for Minimal Counterexamples to the Erdős–Gyárfás Conjecture

## Problem Statement and Prior Literature

In 1995, Paul Erdős and András Gyárfás (**Erdős Problem #64**; Erdős, *Some old and new problems in various branches of combinatorics*, *Discrete Mathematics* 165–166 (1997), 227–231) conjectured that every nonempty finite simple graph $G = (V, E)$ of minimum degree $\delta(G) \ge 3$ contains a cycle whose length is a power of two ($2^k$ for some $k \ge 2$).

For a minimal counterexample $G = (V, E)$ of order $n = |V|$ and size $m = |E|$ (minimizing $(n, m)$ lexicographically over all counterexamples), let $L = \{v \in V : d_G(v) = 3\}$, $H = \{x \in V : d_G(x) \ge 4\}$, $\ell = |L|$, $h = |H|$, $H_4 = \{x \in H : d_G(x) = 4\}$, $H_5 = \{x \in H : d_G(x) \ge 5\}$, and $L_i = \{v \in L : |N_G(v) \cap H| = i\}$ for $i \in \{0, 1, 2\}$:

- **Avery Carr** (*Every Minimal Counterexample to the Erdős–Gyárfás Conjecture is Predominantly Cubic*, `arXiv:2605.22844v1`, May 2026) proved that $H$ is an independent set, every vertex in $L$ has a neighbor in $L$, and $\ell \ge \frac{4}{7} n$.
- **Guillaume Ducoffe and Bogdan Dumitru** (*Towards a more structured search for Erdős–Gyárfás counter-examples*, `arXiv:2609.28594v1`, September 2026) introduced the length-$2$ doubling graph $M$ on $H$ (whose edges correspond to $L_2$), proved that $G$ contains no $2^j$-subdivision ($j \ge 1$) of a multigraph of minimum degree $\ge 3$ (Theorem 3.9), and applied the generic $2$-degenerate bound $|E(M)| \le 2h - 3$ to deduce:
  1. **Edge-density bound (Theorem 3.3)**: $m \le 2n - 2$.
  2. **Doubling and degree-$3$ bounds (Lemma 3.6 & Theorem 3.7, SAT constraints `(C₂)` and `(C₃)`)**: $|L_2| \le \max(0, 2h - 3)$ and $\ell \ge \frac{2}{3} n + 1$ ($3h + 3 \le n$).
  3. **Density Question (Section 6, *Perspectives*, p. 12)**: Ducoffe and Dumitru ask whether every minimal counterexample satisfies $m \le \frac{3}{2} n + o(n)$, and discuss sharpening the structural bounds on $h$, $|L_2|$, and $m \le 2n - 2$ via $2^j$-subdivision packing.

## Verified Main Theorems

All proofs are pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

| Module | Main Declaration | Verified Statement | Improvement over Prior Art |
| :--- | :--- | :--- | :--- |
| `C4FreeDegeneracy.lean` | `c4Free_minDegree_3_card_ge_10` | Unconditional $n \ge 10$ for every nonempty $C_4$-free graph with $\delta(G) \ge 3$ | Tight at the Petersen graph ($n = 10$) |
| `C4FreeDegeneracy.lean` | `c4Free_degeneracy2_edges_le_2_mul_sub_5` | $\lvert E(M)\rvert \le 2\lvert V(M)\rvert - 4$ ($\lvert V\rvert \ge 4$) and $\lvert E(M)\rvert \le 2\lvert V(M)\rvert - 5$ ($\lvert V\rvert \ge 6$) for every $C_4$-free $2$-degenerate graph $M$ | Sharpens generic $2\lvert V\rvert - 3$ via $\operatorname{ex}(4, C_4) \le 4$ and $\operatorname{ex}(6, C_4) \le 7$ |
| `SubdivisionReductions.lean` | `exists_minimalErdosGyarfasCounterexample` | Lexicographically minimal $(n, m)$ counterexample exists whenever $\neg\text{ErdosGyarfasConjecture}$ | Kernel-verified non-vacuity of minimal-counterexample reductions |
| `SubdivisionReductions.lean` | `dyadic_subdivision_card_bounds` | Any $k$ pairwise internally disjoint $2^j$-subdivision blocks ($j \ge 1$) on $S \subsetneq V$ satisfy $k = 0$ ($\lvert S\rvert \le 1$), $k \le 2\lvert S\rvert - 3$ ($\lvert S\rvert \ge 2$), $k \le 2\lvert S\rvert - 4$ ($\lvert S\rvert \ge 4$), $k \le 2\lvert S\rvert - 5$ ($\lvert S\rvert \ge 6$) | Formalizes and sharpens Ducoffe–Dumitru Theorem 3.9 |
| `SubdivisionReductions.lean` | `minimal_counterexample_lowDeg2_le_sub_5` | $\lvert L_2\rvert \le 2h - 4$ ($h \ge 4$) and $\lvert L_2\rvert \le 2h - 5$ ($h \ge 6$) | Improves Ducoffe–Dumitru Lemma 3.6 / `(C₃)` ($\lvert L_2\rvert \le 2h - 3$) |
| `SubdivisionReductions.lean` | `minimal_counterexample_highDeg_3_mul_add_5_le` | $3h + 5 \le n$ and $2n + 5 \le 3\lvert L\rvert$ whenever $h \ge 6$ or $n \ge 20$ | Improves Ducoffe–Dumitru Theorem 3.7 / `(C₂)` ($3h + 3 \le n$) |
| `DyadicSubdivisionDensity.lean` | `minimal_counterexample_edge_density_sub_double` | $109\,m + 290 \le 209\,n$ ($m \le \frac{209}{109}n - \frac{290}{109} \approx 1.91743\,n$) for every minimal counterexample, and $109\,m + 483 \le 209\,n$ for $h \ge 6$ | Improves $m \le 2n - 2$ (Ducoffe–Dumitru Theorem 3.3) toward the §6 question $m \le \frac{3}{2}n + o(n)$ (leading slope $\frac{3}{2} + \frac{91}{218}$, so a linear gap remains) |
| `DyadicSubdivisionDensity.lean` | `minimal_counterexample_bipartite_edge_density` | $10\,m + 29 \le 19\,n$ ($m \le 1.90\,n - 2.9$) for every bipartite minimal counterexample (`G.IsBipartite`), and $10\,m + 48 \le 19\,n$ for $h \ge 6$ | Improves $m \le 2n - 2$ to $1.90\,n - 2.9$ on bipartite counterexamples toward the §6 question |
| `Questions.lean` | `erdosGyarfasConjecture_iff_no_sub_double_counterexample` | Exact logical equivalence (`↔`) reducing `ErdosGyarfasConjecture` to the sub-double regime | Assumption-free `#frontier` reduction |

## Proof Outline for `109 m + 290 ≤ 209 n`

1. **Small-$h$ cases**: For $h = 0$, $G$ is cubic ($2m = 3n$, $n \ge 10$). For $h = 1$, $H = \{x\}$ has $L_2 = \emptyset$ and $d(x) = \lvert L_1\rvert$; $C_4$-freeness around $x$ forces $1 \le \text{deg}_R(u)$ for all $u \in N(x)$ and $\text{deg}_{N(x)}(z) \le 1$ for all $z \in R = V \setminus (\{x\} \cup N(x))$, yielding $2\lvert L_1\rvert + 1 \le n$ and $4m + 7 \le 7n$.
2. **Global $L_1$-chain peeling + $L_2$-cap extension ($h \ge 2$)**: Every $u \in L_1$ has $\text{deg}_{L}(u) = 2$ (hence $\text{deg}_{L_1}(u) \le 2$ and $\text{deg}_{L_0}(u) + \text{deg}_{L_1}(u) + \text{deg}_{L_2}(u) = 2$), while every $z \in L_2$ has $\text{deg}_{L}(z) = 1$ (so disjoint subsets of $L_1$ have disjoint $L_2$-neighborhoods).
   - **Path components $C$ of $G[L_1]$**: Extending the endpoints of $C$ into $N_{L_2}(C)$ whenever they lack an $L_0$-edge and greedily slicing into $3$-vertex paths extracts $B_p(C)$ pairwise disjoint length-$4$ ($2^2$) subdivision blocks on $H$ inside $C \cup N_{L_2}(C)$ with $\lvert C\rvert \le 3 B_p(C) + \sum_{u \in C} \text{deg}_{L_0}(u)$—completely eliminating any $+\lvert L_2\rvert$ boundary loss. Summing over all path components yields $\ell_{1p} \le 3 B_p + 3\ell_0$.
   - **Cycle components $C$ of $G[L_1]$**: Triangles ($r = 3$) are impossible because $C_4$-freeness forces $\text{deg}_C(x) \le 1$ for all $x \in H$, leaving $\delta(G \setminus C) \ge 3$ and contradicting minimality. Cycles of lengths $r = 4$ and $r = 8$ are power-of-two cycles. Every cycle of length $r \ge 6$ with $r \ne 8$ yields $\lfloor r / 3 \rfloor$ blocks on $H$ satisfying $3r \le 11 \lfloor r/3 \rfloor$ (and $2r \le 7 \lfloor r/3 \rfloor$ when $r$ is even).
   - **Pentagon ($r = 5$) $(H_4, H_5)$ rescue budget**: $C_4$-freeness forces $\text{deg}_C(x) \le 2$ for all $x \in H$, so minimality of $G \setminus C$ forces a vertex $a \in H_4$ adjacent to two consecutive vertices $(v_0, v_1)$ of $C$. The complementary triple $[v_2, v_3, v_4]$ forms a length-$4$ block on $H$. Either an endpoint of $[v_2, v_3, v_4]$ attaches to $H_4$ (consuming $\ge 3$ incident $H_4$-edges, counted in $q_{5,4}$) or both endpoints attach to $H_5$ (consuming $\ge 2$ incident $H_4$-edges and forming an internal-to-$C$ length-$4$ subdivision block on $H_5$, counted in $q_{5,5}$). Thus $3 q_{5,4} + 2 q_{5,5} \le 4 h_4$ and $q_{5,5} \le 2 h_5$.
3. **Integer Farkas closure**: Combining $\ell_2 + 3 \le 2(h_4 + h_5)$, $B_p + q_{5,4} + q_{5,5} + B_o + 3 \le 2(h_4 + h_5)$, $\ell_{1p} \le 3 B_p + 3\ell_0$, $3\ell_{1co} \le 11 B_o$, $3 q_{5,4} + 2 q_{5,5} \le 4 h_4$, and $q_{5,5} \le 2 h_5$ with weights $(127, 66, 18, 6, 8, 8)$ yields $218 m + 579 \le 418 n$, and parity gives $109 m + 290 \le 209 n$ (and $109 m + 483 \le 209 n$ when $h \ge 6$).


## Cyclic bipartite shores: at most five deficits or one-sided six

The early-draft specification `BipartiteShoreTargetConjecture` is proved
as `bipartiteShoreTargetConjecture_proved` in `BipartiteShoreTheorem.lean`.
The stronger statement
`vertex_minimum_excludes_subcubic_bipartite_small_deficit_of_order`
applies to a dyadic-free auxiliary graph of order `m` whenever
`2 * m + 6 < 3 * n`, where `n` is the unrestricted vertex minimum.
The auxiliary graph need not embed into the counterexample; in particular
it may have the same order or even be larger.
It excludes cyclic bipartite subcubic graphs with total deficit at most
five, or at most six with all deficient vertices on one side. For an
induced shore in a cubic graph the deficit counts edges crossing the cut.
This does not exclude tree shores. Balanced six-deficit shores have the separate reduction below.

The range of new interest is the four-edge, five-edge and one-sided six-edge
cases. [Power-of-two cycles in Petersen covers and sparse graphs, Theorem 7.3
and Corollary 7.4](https://hexagonmath.org/pdf/2612.01080v1#page=14) already
give the basic binary suppression and the exclusion up to three edges.
[Ducoffe and Dumitru](https://arxiv.org/abs/2609.28594) give the underlying
uniform subdivision reduction. [The four-port residue
conditions](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/four-port-residues/)
concern lengths through shores, not an exclusion of all cyclic bipartite
shores in the range above. The related [Lean structural
theorems](https://github.com/patators-commits/erdos-64-structural) address
connectivity of bipartite minima, the degree-three partition and two-terminal
gadget reductions. This target is not the surface-embedding statement in
[#917](https://github.com/tomato414941/truth-mines/pull/917), and does not solve
general Erdős Problem #64 or the balanced six-deficit case.

### Descent proof

1. Restrict to a component containing a cycle and prune vertices of degree zero
   or one. This preserves the cycle and never increases the total deficit. The
   remaining deficient vertices all have degree two.
2. For the cubic-column base, remove the degree-two branches and compare
   the two part sizes using the degree-sum equality. In the two-defect and
   three-defect cases relevant to this descent, the map then has at most
   one more row than cubic columns. A proper range avoiding every row unit
   in codimension one must be the even-weight hyperplane. Every cubic column
   has odd weight, so such a range is impossible. This replaces the
   terminal-surgery argument in the first draft.
3. Binary compression uses vertices on one side as branch candidates. If the
   incidence map has a nonzero kernel vector or hits a row unit vector, keep
   its support. Pair two selected neighbours at each applicable centre on the
   opposite side. The unit exception loses at most one incidence. Every simple
   cycle lifts to a simple cycle of twice its length since centres are distinct
   and disjoint from the branches; a repeated compressed edge is a four-cycle
   upstairs. Join two copies at the sole degree-two vertex if needed. The
   comparisons below always choose the no-larger side as branch candidates.
   The same reduction forbids an omitted degree-two column lying in the image:
   include that single deficient branch and use the zero-syndrome vector, so
   there is again at most one degree loss to repair. Only the actual support
   must be below half the minimum order. If there are `b` rows and the
   selected support has size `s`, counting the retained incidences on
   both sides gives `3 * s <= 2 * b + 1`: all but at most one row has
   even weight at most two, or all rows are even with one deficient
   selected branch. Since the total deficit is at most six, the smaller
   part has at least `b - 2` vertices. Thus
   `4 * b + 2 <= 2 * m + 6 < 3 * n`, giving the strict half-order bound
   in both the kernel/unit test and the omitted-column test. Reuse the simple
   subdivision lifting in `SubdivisionReductions.lean`.
4. Let `A` denote the smaller side and `B` the other side. For `a` and `b`
   degree-two vertices on the two sides, degree sums give
   `3 * (|B| - |A|) = b - a`. When there are three deficits,
   `(a,b)=(0,3)` so the full-rank incidence map has codimension one; a
   hyperplane omitting all units has even-weight columns, contradicting
   cubic degree. With four, five or one-sided six deficits the profiles are
   `(2,2)`, `(1,4)`, `(0,6)`. Restrict columns to cubic vertices of
   `A`; the codimension is exactly two.
5. The checked lemma `exists_three_color_boundary_labels` then supplies all
   three colours at every cubic centre and two different colours at each
   omitted degree-two centre. Drop one colour and suppress centres to obtain a
   smaller bipartite graph of the other two colours. The verified lemma
   `exists_three_color_deletion_with_loss_le` bounds the deficit after the
   best deletion by `floor(2 * (a + b) / 3)`: each original deficient branch
   survives two of the choices, and each degree-two centre loses one retained
   incidence in two choices. Thus four, five and one-sided six deficits reduce
   respectively to at most two, three and four. In the two latter cases this
   graph has a cyclic component: with at most three deficits it has an edge
   from a cubic centre and a forest with an edge needs at least four deficits;
   with one-sided six all retained branches have degree at least two.

### Verified compression and rank bounds

The compression and cycle-lifting steps now accept a separate dyadic-free
input graph, not only a subgraph embedded in the original minimum
counterexample. This matters when the induction recurses on a compressed
graph. The finite rows and branch sets are explicit in
`PairingCompression.lean`, `BinaryIncidenceCompression.lean`, and
`ColourDeletionAccounting.lean`.

For arbitrary high degrees, `ShoreIncidenceRank.lean` counts one variable
per ordinary branch and one per incidence at each high branch. At each
centre one enforces parity and forces every incidence outside a retained
triple to zero. A nonzero solution would compress to at least two vertices
of positive degree below three; a single leaf can be deleted, and a single
degree-two vertex repaired with a bridge between two copies. The strict
half-order bound is required for the latter step. The two defects must
therefore occur in distinct high blocks. `BinaryDefectDimension.lean` bounds
the kernel dimension by twice the number of high blocks minus two via
Chevalley–Warning. This differs from Theorem 7.5 of
[Power-of-two cycles in Petersen covers and sparse graphs](https://hexagonmath.org/pdf/2612.01080v1#page=15),
which chooses local linear spaces with nonzero weights at least three
before imposing parity. The arbitrary-degree three-defect obstruction is
proved in
`CyclicShorePruning.lean`, in
`vertex_minimum_excludes_cyclic_bipartite_shore_three_defects`. If an
unrestricted vertex-minimum counterexample has order n, a dyadic-free
bipartite graph of order at most n with at most three vertices of degree
below three is acyclic. There is no maximum degree assumption and the
auxiliary graph need not embed in the counterexample. The numerical form
in `ShoreForestOrder.lean` bounds the order of such a shore by 1, 2, or 4
when at most 1, 2, or 3 vertices are affected. The direct corollary in
`LowDegreeBipartizingVertex.lean` shows that any vertex whose removal makes
a vertex-minimum counterexample bipartite has degree at least eight.
The quantitative surplus bound in `ArbitraryBipartiteShoreInequality.lean`
does not cap the degree or number of defects. It yields the equality
profile in `BipartizingDegreeEightProfile.lean`: at degree eight every
bipartition off the apex splits its neighbours four and four, all of
degree three, and the two parts have the same order and degree surplus.
These statements do not exclude a degree-eight apex or resolve general
Erdős Problem #64.

### Application to cubic edge bipartization

The exact-order extension yields
`vertex_minimum_cubic_bipartization_at_least_four` in `CubicBipartization.lean`.
Every bipartite spanning subgraph of a cubic counterexample of minimum
order among **all** counterexamples omits at least four edges. Complete
any proposed bipartite spanning subgraph to its entire colour cut.
For the numbers of internal edges in the two parts, the difference is
divisible by three by cubic handshaking. If their sum is at most three,
it is at most two or all three edges are on one side. The resulting
bipartite subgraph has at most four deficits, or six deficits on one side,
so it would be a forest, inconsistent with its edge count.

This conclusion is about the unrestricted vertex minimum; it is not a
proof of the conjecture for arbitrary cubic graphs that can be made
bipartite by deleting at most three edges. It makes no claim about a
minimum taken only among cubic graphs.

### Balanced six deficits reduce to two

`vertex_minimum_balanced_six_cyclic_shore_to_two_defects` in
`BalancedSixShore.lean` applies to a dyadic-free cyclic bipartite
subcubic graph of order `m >= 10`, with three units of deficit in
each part and `2 * m + 4 < 3 * n`. It produces a simple dyadic-free
graph of order at most `floor((m + 2) / 3)`, cubic except at precisely
two degree-two vertices. The resulting graph need not be bipartite.
The hexagon and the theta made of three length-three paths have six
balanced deficits and no dyadic cycle; the theorem does not exclude
those smaller shores.

Prune a leaf or isolated vertex first: doing so preserves a cycle and
leaves at most five deficits, which the preceding theorem excludes.
The ordinary incidence columns of the resulting shore give a
three-dimensional binary quotient. A missing nonzero quotient label
permits the earlier two-bit compression, so the row and omitted-port
labels together use all seven nonzero labels. The first and second
moments of the seven functional weights on the six boundary labels
yield a functional of weight at most two, unless the six labels are
distinct. In the latter case, a label shared by a row and an omitted
port gives a unit response with one deficient branch. Otherwise the
row labels form four points with at most one three-point zero-sum line,
and deleting the deficient star at a row off that line leaves at most
five deficits or six on one side. Both compression cases account
exactly for the two resulting losses.

[Power-of-two cycles in Petersen covers and sparse graphs, §§6–7](https://hexagonmath.org/pdf/2612.01080v1#page=11)
treats two-defect graphs and binary suppression.
[Matched residual shores](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/residual-four-divisible-cycles/)
study the stronger exclusion of cycles divisible by four under matching
hypotheses. The reduction here uses only a balanced six-deficit
bipartite input without dyadic cycles; it does not eliminate
general two-defect graphs or prove Erdős Problem #64.

### Compact two-defect witnesses and narrow bipartite interfaces

A **compact two-defect witness** has order `m` with `2 * m < n`, is
dyadic-cycle-free, and is cubic except at two degree-two vertices.
`TwoDefectBipartization.lean` proves that such a witness on at least
twelve vertices that can be made bipartite by deleting two vertices
yields a strictly smaller witness on at most `ceil(m / 3)` vertices.
The balanced-six descent applies after deleting an adjacent pair;
for a nonadjacent pair, restoring both vertices using majority
colours loses at most two edges. This is a descent for large witnesses,
not a claim of nonexistence.

`TwoDefectCover.lean` proves that deleting a degree-two port and taking
the bipartite double cover either produces a dyadic cycle **in the
cover** or yields a two-defect witness of order at most `2 * m / 3`.
A dyadic cycle in a cover need not project to a simple cycle.
Adjacent degree-two ports can also be removed together, yielding a
strictly smaller witness. `TwoDefectCuts.lean` shows that for an
order-minimum compact two-defect witness, every proper nonempty shore
has at least three total cut edges plus intrinsic deficits. A
two-edge cut therefore puts one original defect on each side.
[Power-of-two cycles in Petersen covers and sparse graphs, §6](https://hexagonmath.org/pdf/2612.01080v1#page=10)
already uses two-defect witnesses and proves their minimum
biconnectivity; the cover descent and quantitative bipartization
descent here use the balanced-six result.

`ThinBipartiteInterface.lean` treats arbitrary degrees: discard
interface vertices retaining at most one incidence, leaving at most
one unit of total positive deficit for each interface vertex.
With at most three shared vertices and enough ordinary vertices,
this gives an impossible bipartite shore. It also proves a
three-edge-cut consequence: a nonempty bipartite shore with cut
size at most three has order plus two at most that cut size.
In particular a bipartizing apex cannot lie across a cut of size
at most three from a shore of at least two vertices.

`UniqueHighApexTrim.lean` rules out degree eight when the bipartizing
vertex is the only high-degree vertex. Keeping three same-coloured
contacts leaves an otherwise spanning bipartite subcubic graph with
exactly five units of deficit. The theorem does not rule out
degree eight when other high-degree vertices remain.

### Parity and uniqueness of a bipartizing apex

If removing a vertex from an unrestricted vertex-minimum counterexample
makes the graph bipartite, each colour contains at least four neighbours
of that vertex. The colours off it have equal order, so the original
counterexample is of odd order. To count the branches it suffices to
choose a spanning subgraph minimizing the same apex's degree: all
its contacts in that subgraph must be cubic, or one more edge could
be dropped. This does not change the colour classes. The exact
branch-incidence row budget and the degree sum then force equality.
If the apex is the only high-degree vertex, its degree is even and
at least ten. See `ApexBipartitionParity.lean`.

`vertex_minimum_bipartizing_apex_unique` in `ApexUnique.lean` also
shows that there is at most one such vertex. Two candidate colourings
give a nonempty agreement class away from the two candidates, whose
vertices keep all neighbours in that class or at its two-vertex
interface. Omitting any edge inside the interface, the class and its
interface would form a bipartite thin shore, which is impossible.
Neither result asserts the existence of an apex, or excludes
all odd-order or all nonbipartite counterexamples.

### Closed-neighbourhood contraction

`vertex_minimum_has_clean_dyadic_neighbour_path` in
`ClosedNeighbourhoodContraction.lean` gives, at **every** vertex of an
unrestricted order-minimum counterexample, a dyadic-length simple path
between two different neighbours, with all internal vertices outside
the closed neighbourhood. Contract the closed neighbourhood to one
root. Four-cycle-freeness prevents an exterior vertex from losing a
degree, and each original neighbour supplies a distinct exterior
contact for the root. A dyadic cycle in the strictly smaller
contraction has to pass the root, and must use different original
contacts or it already lifts unchanged. Consequently each vertex
lies on a cycle of length `2^k + 2`, not necessarily `2^k`;
at a bipartizing apex the two contacts have the same colour.

[Ducoffe and Dumitru, Lemma 2.1](https://arxiv.org/html/2609.28594v1#S2)
contract a single edge to obtain a cycle of length `2^k + 1` through
that edge. [Dyadic terminal path conditions, IIS 2611.00579](https://isitsolved.com/journal/2611.00579/a-lean-formalization-of-iis-2611-00577-and-bounds)
use identification of a pair. The present conclusion records that
all internal path vertices avoid the entire closed neighbourhood.
It does not convert such a single path into a dyadic simple cycle
in the original graph.

### Two-vertex separators at a bipartizing apex

`ApexShoreContactBound.lean` proves a constraint on **any unrestricted
order-minimum** counterexample that becomes bipartite after deleting
a vertex `u`. If removing `u` and another vertex leaves a nonempty
shore, that shore contains at least three neighbours of `u` in each
colour and at least four in one colour. If the second separator
vertex has at least two neighbours in the shore, the colour opposite
that vertex is the one with at least four apex neighbours.

For the proof, retain the second separator vertex when it has at
least two neighbours in the shore, omitting its edge to the apex;
otherwise omit the vertex. Off the apex this leaves at most one
degree-two exception. Keeping just one colour of the apex links
leads to the three-defect forest obstruction, except for one
possible four-defect profile. There the defects split `(3,1)`
between the parts; comparing the two sides' degree excess rules out
that split even without bounds on the original degrees.

A two-vertex separator avoiding `u` would isolate a wholly
bipartite shore with only two interface vertices, which is excluded
by the thin-interface theorem. Thus every two-vertex separator
contains `u`, and its two sides supply at least fourteen distinct
apex neighbours in total. In particular no such separator is
possible when the degree of `u` is at most thirteen. This does not
establish that all minimum counterexamples have a bipartizing apex,
or exclude separators at larger apex degrees.

[Ducoffe and Dumitru, Section 2](https://arxiv.org/html/2609.28594v1#S2)
analyze bridges and cut vertices of minimum counterexamples; the
[cut-side odd-cycle condition, IIS 2611.00573](https://isitsolved.com/journal/2611.00573/both-sides-of-a-cut-vertex-in-a-minimal-erdos-gyarfas)
also concerns deletion of a single vertex. The assertion above is
restricted to the apex-bipartite case and counts contacts across
a separator of size two; it is not a general connectivity theorem
for Erdős–Gyárfás counterexamples.

### High contact on each side of a two-vertex separator

`lex_minimum_two_vertex_separator_local_high_profile` in
`ApexSeparatorBalance.lean` no longer assumes bipartiteness.
Take a minimum counterexample, breaking ties by edge count.
If both shores of a two-vertex separator have at least three
neighbours of a designated separator vertex on their side, then
the other separator vertex has exactly two neighbours in each
respective shore, the separator vertices are nonadjacent, and the
shore sizes differ by at most one. The designated vertex may
differ between the two shores.

Retain the designated vertex in each shore. If the other
separator vertex sends only one edge into the shore, omit it and
retain the shore endpoint of that edge; otherwise keep the
separator vertex. In either case there is just one possible
degree-two exception. Identifying that exception in two copies
gives order `2m - 1` and exactly twice the original edge count
(`OnePointDouble.lean`). A simple cycle stays in one copy.
Order minimality rules out two shores with just one low-side
contact. In the mixed one- and two-contact case, both doublings
have the original order, but at least one has strictly fewer
edges: the original graph pays for an edge omitted by both
parts. This contradicts the edge-count tie breaker.

At a bipartizing apex the shore contact theorem supplies the
high-contact hypothesis on both sides, and the odd order forces
the sizes to differ by exactly one. The second separator vertex
has degree four. An apex-bipartite minimum counterexample has
no one-vertex separation, and if the apex is its only possible
high-degree vertex there is no two-vertex separation either
(with the edge-count tie breaker).

The one-point graph gluing is standard; compare [Ducoffe–Dumitru,
Theorem 2.3](https://arxiv.org/html/2609.28594v1#S2) for one-vertex
cuts, and [Sharp Power-of-Two Cycle Bounds, Remark 4.2 and
Theorem 4.1](https://hexagonmath.org/pdf/2612.04340v1#page=12) for
point-gluing and width constraints on two-vertex shores. The result
above applies without a treewidth bound, but it does not handle
arbitrary shores where neither separator vertex has three
neighbours, or establish the Erdős–Gyárfás conjecture.
