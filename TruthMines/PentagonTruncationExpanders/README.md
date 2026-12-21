# Exact even cycle lengths in pentagon truncations of expanders

Related to [Erdős Problem 64](https://www.erdosproblems.com/64).
The exact graph theorem is an **unproved Lean target**. The argument
below is author-checked on paper, not an independent review.

A quotient graph is replaced by connected disjoint patches of
bounded size, with one link for each quotient edge. The only local
condition is that among any three distinct incident quotient edges
at a patch, some two ports have internal paths whose lengths differ
by one or two. In particular, any three distinct ports of a pentagon
include a distance-two pair and give paths of lengths two and three.
This works for every assignment of incident edges to pentagon ports.
Adjacent port pairs of a pentagon need not be flexible: their two
lengths are one and four. Likewise, any three hexagon ports include
two of the same parity and give paths of lengths two and four.

For the exact parameters see `TargetConjecture` in `Statement.lean`.
For fixed patch bound B and quotient degree bound Δ, if H has order n
and positive edge expansion α, the target implies every even length in
an interval with lower endpoint O(B,Δ)(α⁻² log²(2n)) and upper endpoint
Ω(B,Δ)(α⁶ n / log⁴(2n)), whenever the interval is nonempty. In particular,
a sufficiently large pentagon truncation contains a power of two if
α⁸ n exceeds a sufficiently large constant times log⁶(2n). There is
no girth assumption, no surface embedding, and no assumption about
the frequency of flexible turns along quotient paths. This does not
resolve the Erdős–Gyárfás conjecture for an unrestricted graph.

An application is a sufficiently large cubic edge-expander with a
2-factor consisting of cycles of length at most six: a square is
already a dyadic cycle, and the triangles, pentagons, and hexagons
all satisfy the local condition. Contract the rings, discard loops,
and keep one link per parallel class. Any quotient cut loses at most
a factor six this way; each side of a quotient cut represents at
least three times as many original vertices. Thus the simple
quotient keeps at least half of the input edge expansion after
contraction. No second triangle replacement is needed.

## Paper proof for the precise parameters

Use the notation of the Lean statement:
D=2R, w=B(D+1), K=8w+2B+1, Q=4q, and
T=1+(2D+1)(1+ΔS). The size condition is
64Δ(3K+2)T ≤ αn. We use q≥2000w² and
αS≥4096Δ(D+1)(K+1)Q.

**Pruning.** Delete specified vertices, interspersing the deletions with
the removal of any nonempty set of order at most half the current
remainder whose internal edge boundary is below α/4 times its order.
If at most αn/(32Δ) specified vertices are deleted, the first total
removed set U to reach n/2 would have order at most 3n/4. Its boundary
is at least αn/4 and at most αn/32+3αn/16, a contradiction.
Here α≤Δ follows by testing a singleton. The parameter conditions
imply n≥4, so an individual deletion at the crossing also gives
order at most 3n/4. In general, if f specified vertices are deleted,
the final complement of the pruned core has order at most 4Δf/(3α):
apply the original expansion to U and bound its boundary by
Δf+(α/4)|U| by summing across the pruned sets. The pruned core has
edge expansion α/4 and order greater than n/2. Its diameter is at
most D, since at most R growth steps make a ball larger than half
its order by (1+α/(4Δ))^R≥n.

**Finding a three-armed patch.** In turn, remove all earlier chosen
tree vertices and prune H. In the remaining core take a BFS tree
trimmed to T vertices (every initial segment of the BFS order is
connected in the tree). It has tree diameter at most 2D, and this
is possible since the total construction removes fewer than n/64
specified vertices. Call a tree edge heavy if both parts after its
removal have order at least S. The heavy edges, if nonempty, form
a connected subtree: every intervening edge separates a side of
each of the two original heavy edges. If this subtree has no
degree-three vertex it is a path with at most 2D+1 vertices, with
branches of order less than S at its vertices. This gives fewer
than T vertices. If there are no heavy edges, a centroid of the
original tree likewise has branches of order less than S because
T≥2S, also impossible. Thus some vertex has three incident tree
branches each of order at least S. Trim three to exactly S with
roots at its three neighbors. Their radii in the trees are at
most 2D. Make 3K such vertices into switches by retaining a
flexible pair of arms, and make two more into junctions by retaining
all three arms. All tree pools are vertex-disjoint. The construction
uses only the three-port condition, not that each of the three
pairs is flexible.

**Protecting the shallow part.** In a retained arm, protect its vertices
whose rooted descendant subtree has size greater than
u=floor(S/(8Q)). This prefix is ancestor-closed, contains the arm
root, and has at most 8Q(2D+1) vertices: descendant sets on one
level are disjoint. Any at most Q deletions outside the protected
prefix block at most Qu≤S/8 vertices from their root. During routing
the forbidden set for pruning consists of all protected prefixes,
the 3K+2 switch/junction vertices, and the already used quotient
vertices, including the individual deletions described below.
Under the Q budget, its size is at most
100Q(D+1)(K+1), using at most 6K+6 arms; it is also at most
(3K+2)T+Q≤αn/(32Δ). The capacity condition makes the pruned-out
set smaller than S/4. A not-yet-used arm therefore always has a
root-to-core path of length at most 2D along its tree, stopping at
first contact with the core and avoiding old used vertices. Other
prefixes are disjoint from the arm. The core avoids all prefixes.
A path inside the core may use other arms' unprotected vertices,
which is already covered by the Q bound.

**Connections, including one of adjustable length per chain.** A
connection goes between the designated physical ports of two
switch or junction patches. It uses their two links and first-contact
arm paths joined by a shortest path in the core. The quotient path
is simple: the arm paths are in disjoint pools and are outside the
core except for their contacts. Lift the intermediate patch visits
by fixed simple routes through those patches. The physical length
is at most B(5D+2), since each link together with one internal
traversal costs at most B. No future connection uses a previously
retained quotient vertex except at a designated junction.

For a connection of approximate prescribed length L, first enter
the core from the source arm. Grow the quotient path by removing
its current endpoint and pruning inside the previous core to obtain
a nested core, then append a shortest path to that new core in the
old one. Only its final point belongs to the new core; its interior
misses the old constructed path. The protected-prefix estimate
continues to hold because the original expansion comparison
applies to all these deletions and prunings together. Each
extension increases the physical length by an integer in
[1,BD]. Stop when the current length first reaches
L-B(3D+1)-BD. Connect to the target arm by a shortest path within
the final core followed by its first-contact arm path and last
link, adding at most B(3D+1). The result has length in
[L-8w,L]. In the uses below L is larger than B(6D+3), so the
initial source route is below the stopping threshold.

**Parity and exact length.** Build three separate chains of K switches
between the two junctions, using distinct arms at each junction.
For each chain make K short connections and reserve the final
connection for length adjustment. The total of its K short
connections and K shorter switch traversals costs at most
K B(5D+3). Use the final connection to bring each open chain's
shortest length into [q/2-2B-8w,q/2-2B], which is possible with
q≥2000w². With the planned bounds, each chain uses at most q/2
physical edges while being constructed, hence at most that number
of quotient links. The specified individual deletions together
with all used vertices stay below Q=4q; at an intermediate step
the same bound follows from the stopping rule and one-step
overshoot, so this budget is not a retrospective assumption.

Fix one spanning tree in each junction patch. To the open length
of each chain add its two port depths in the two trees, and choose
two chains whose resulting integers have the same parity.
Closing the chosen chains with the two tree paths gives an even
cycle: the tree distance differs from the sum of the two depths
by twice a common-prefix length. All interior quotient patch
visits of the two chains are disjoint, and the only visits to
junction patches are the two spanning-tree paths. Every choice of
switch routes thus gives a simple physical cycle. Its all-short
length lies between q-16w-4B and q. The chosen chains have 2K
switches with increments one or two. Pair the unit switches and
use all size-two switches singly. This gives every even increment
up to at least 2K-1, larger than 16w+4B. Use the required
increment to reach q.

## Lean verification and remaining work

- `Statement.lean` gives the exact graph replacement, actual SimpleGraph
  cycle predicate, volume assumptions, and the unproved
  target proposition.
- `ProtectedTripods.lean` checks the level-by-level mass bound
  and deletion-loss bound used to protect an arm.
- `SmallRingPorts.lean` proves the corresponding actual path pairs of
  lengths two/three in a pentagon and two/four in a hexagon.
- The tree fork, nested pruning and weighted connection construction,
  and the final graph assembly are not yet Lean theorems. The
  first integration step is to represent the rooted arm by a
  spanning tree with a unique parent, prove same-level descendant
  disjointness, and derive the accessibility predicate from
  the two proved mass inequalities.

## Comparison to known results

- [MathLab, Section 9](https://hexagonmath.org/2612.01080v1)
  treats pentagon truncations given two simple faces with a proper
  shared edge. It also classifies the union of pentagons under
  short-cycle exclusions. The target here allows arbitrary
  rotations and substitutes an expansion hypothesis.
- [Ra fangtang, Theorem 1.4](https://hexagonmath.org/2612.04340v1)
  gives exact intervals for triangle-replaced expanders under
  an unshared-corner condition. For pentagons adjacent ports may
  force an increment of three; the extra arm, chosen from a short
  large tree, avoids that transition rather than assuming a
  dense supply of usable turns on the final path.
- [Nostos](https://zenodo.org/records/24635956) proves the
  high-girth case of #64 and a lower bound on short-cycle packing
  in potential counterexamples. The physical graph here may have
  a pentagon at every quotient vertex, so the high-girth
  hypothesis is not applicable.
- [Lyngsie and Merker](https://arxiv.org/abs/1904.05076) use
  independent length switches in cubic graphs for specified
  residues, not this exact interval.

No priority claim is made. The live prior-art checker timed out
for arXiv; the cited closest primary papers were compared directly.
