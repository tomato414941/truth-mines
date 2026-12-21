# Exact even cycle lengths at uniform polynomially weak expansion

**Draft: author-checked paper argument; Lean checks the exact target type and specific helper theorems only.** Let D be fixed.
For sufficiently large n, let G be a 2-connected simple n-vertex graph
with minimum degree at least three, maximum degree at most D, and
uniform vertex expansion at least alpha, where 0<alpha<=1. Set
s=ceil(log2(2n)). If alpha^8 n >= C_0 s^6, the argument below
gives every even length in [C s^2 alpha^(-4), c alpha^3 n / s]
for constants C_0,C,c>0 depending only on D. In particular it
gives Erdős–Gyárfás for alpha >= n^(-1/9), since alpha^8 n / s^6
tends to infinity. No short-cycle density
or lower bound on the expansion as a function of the smaller side
other than the uniform alpha is assumed. This is not general #64.

## Prior art and exact scope

No new theorem for constant expansion is claimed. Nostos
[Theorem A](https://zenodo.org/records/25206144) already gives an
interval up to c sqrt(n) for fixed constant expansion and positive
short-cycle coverage, with [Lean sources](https://github.com/Prixkuri/exact-even-cycles-expanders/tree/v1.0.1).
The same archive [N126](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/eg64-expander-linear-exact-even-cycles.en.md)
gives a linear upper endpoint; [N118](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/eg64-even-cycle-lengths-in-expanders-with-deletions.en.md)
allows degree defects/deletions and reaches linear order without the
short-cycle coverage condition. These supersede both the initial
log-squared window and a subsequent n/log(n) window considered here.

The comparison for uniform alpha allowed to decay with n is Nostos
[N404](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/polynomial-expansion-cycles.zh.md):
alpha >= n^(-1/100), every even length in [n^.18,n^.19], paper; and
[N413](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/robust-expansion-lengths.zh.md),
the same interval with arbitrary deletions in a specified budget. The
power profile of Theorem A is a scale-wise stronger hypothesis on
small sets and is not implied by the present uniform bound. This
argument uses N404/N413 for the clean local switch interface; two
changes are (1) charge ordinary residual components once each to
sharpen the short simultaneous link of
[N462](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/two-routes-without-separation.zh.md),
and (2) freeze O(s/alpha) switches before a single long fitted
connector per chain, reusing the protected-prefix route from [#975](https://github.com/tomato414941/truth-mines/pull/975).
No independent review or priority claim.

## 1. Improved short simultaneous linkage

Use the setup of N462. R is an alpha-expander of bounded degree;
Q has q0 vertices and two prescribed roots a,b; first contact with
one of three disjoint absorbing libraries A_1,A_2,A_3 ends a link.
Each library has at most D0 vertices. Two disjoint links to different
libraries are feasible. Some root has access in the library-free
beta-expander B-Q (beta comparable to alpha) to at least
U=ceil(4(D0+q0+1)/alpha) vertices, and from each library at least U
vertices can be reached in at most h steps avoiding Q and the other
libraries. Then the two links can be chosen with total length
O_D((q0+s)/alpha^2 + h), improving the square in q0+s in N462.

Here is the missing improvement. Use unit in-to-out split arcs at
ordinary physical vertices, physical out-to-in adjacency arcs of
capacity at least three, and a unit final arc from each library to
the sink. Route a first simple path P to any first-hit library, say
A_1. After deleting Q except the roots, component diameter is
O_D((q0+s)/alpha), giving |P| within that bound. Indeed in R-X a
component of size at most n/2 has size at most |X|/alpha. For a
larger component, a ball first reaches 2(|X|+1)/alpha in at most that
many steps, then grows geometrically to more than half of R in
O(s/alpha) further steps.

There is a second residual augmentation by feasibility. Consider only
the prefix until first reaching any library inlet (including the used
one). Delete Q and the ordinary vertices of P from the underlying
undirected graph, but for the purpose of shortcutting keep all physical
library vertices. Call the deleted set X. Its size is
O(q0+|P|). Reduce this prefix through the connected components of
R-X: each nontrivial unused component is strongly connected in the
ordinary split network if we allow the hypothetical physical steps
through library vertices. From an input or output state to another
at vertices x,y, an ordinary shortest x-y path costs at most twice
its length plus three (for states at the same vertex, a neighbor
allows a two-edge detour). A singleton can be kept as two states
connected by its split arc rather than contracted. Keep Q's two
roots, the super-source, the in/out states of P, and the library
inlets as separate states with their actual residual arcs. The
witness prefix projects to a directed walk in this auxiliary graph.
Erase directed loops there, so each contracted component is used
at most once. Expand the component steps by shortest physical paths.
If this creates a visit to any library vertex before the intended
inlet, stop at that **first** visit and use its actual inlet arc.
All hypothetical outgoing library steps are thereby discarded; no
actual walk uses them. Insert ordinary split arcs and erase any
remaining directed loops. This gives a valid residual prefix to
a (possibly different) first library inlet.

The sum of sizes of *all* small components of R-X is at most
D|X|/alpha: their external neighborhoods are in X and each x in X
is charged by at most D components. There is at most one large
component, with diameter O_D((|X|+s)/alpha) as above. Hence the
sum of component shortcut lengths plus exceptional steps is
O_D((q0+|P|+s)/alpha), not the maximum diameter times |P|.
If the reached inlet is unused, augment. If it is A_1, follow
the inverse of P starting at that inlet. The out-state of every
vertex of P, including its root, is then reachable at additional
cost O(|P|). Independently connect a root to an unused library
while avoiding A_1: grow the stated two size-U reachable sets
(one in B-Q, the other from a spare library) in R-(Q union A_1).
Each step still gains at least alpha/2 times the current size up
to half of R. This costs O_D((q0+s)/alpha+h) and stops at the
first unused library. Begin the final suffix just after the
last visited vertex of P (at its out-state), or directly at an
unused root if it meets no ordinary vertex of P. Its remaining
split arcs are free. This completes the augmentation. Cancellation
of flow cycles and decomposition preserve vertex disjointness and
total length at most the first path plus the augmentation. Thus
the asserted bound follows.

## 2. Generate disjoint local switches

Write t=1/alpha. All hidden constants in this section depend only
on D. The deletion and centroid-block estimates in
[N410](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/pruning-block-separators.zh.md)
give a 2-connected induced beta-expander from a 2-connected
alpha-expander after w specified deletions: beta=Omega(alpha),
vertex loss O(w t^2), newly deficient vertices O(w t), provided
w is a sufficiently small multiple of alpha^2 n. Its proof uses
pruning, then a weighted centroid of the block tree. In successive
applications both estimates add, with constants changing by fixed
factors. Ordinary expansion pruning alone has vertex loss O(w t)
and leaves diameter O(s t).

For a set of previously used pools of total order w, first prune to
a large 2-connected R. Inside it choose three mutually disjoint BFS
trees of order S and radius O(s t), using temporary ordinary pruning
with earlier trees forbidden. For a fixed l0=Lstar s t^3 (Lstar chosen
once below), let each library be a connected subtree containing the
root and all vertices of rooted descendant mass greater than
floor(S/(16(l0+1))). There are O(l0 s t) library vertices by
same-depth disjointness. After removing <=l0 ordinary vertices
outside the library, at least 15S/16 vertices remain reachable
along the tree from the library. It also has the aggregate access
property for deletion of up to two arbitrary vertices: for each
reachable tree vertex use its last prefix ancestor, or count its
branch among the at most two removed light branches per incident
edge. Formally, removal of a light vertex destroys at most the
threshold mass, while removal of a prefix vertex can separate at
most D light branches, each of that mass, from all surviving
prefix vertices. One may use Nostos's
[N409](https://github.com/Prixkuri/Erdos-64/blob/main/docs/notes/private-terminal-trees.zh.md)
partition-into-pieces alternative instead, with threshold divided
by D.

In R minus the three complete trees prune again to a 2-connected
beta-expander B. The number of vertices below degree three is
M=O((w+S)t). To obtain a bounded source region, retain the clean
region construction of N413, with these parameters:
* For each defective vertex, the union of connected shores of
  vertex boundary at most two, order at most half B and containing
  that vertex has size O(t). One proof is to choose three
  disjoint connected anchors of size >2/beta; a shore avoids at
  least one anchor and its boundary. For a fixed anchor use
  submodularity of external neighborhood cardinality and the
  lower bound two on every nontrivial separating cut in B to
  take unions. The anchor makes such a union at most half B,
  and expansion bounds its order by 2/beta. Thus all these
  bad shores and the defective vertices have O(M t) vertices.
* Connect all defective vertices by short paths in B (the sum is
  O(M s t)); each bad shore meets one of them. Enlarge this
  connected forbidden region to exceed Ks/beta for the Moore
  constant K. Its order O((w+S)s t^2+s t) is a sufficiently
  small fraction of n under the budget below.
* Outside this region the average degree remains at least 5/2
  (bounded degree and only O(M) defects). There is a simple
  cycle C_0 of length <=Ks by the irregular Moore bound.
  The component of B-C_0 containing the forbidden region is
  larger than half B by expansion. Its complement K_0 has
  order O(s t), contains C_0 and avoids all bad shores.

The switch interface is the case analysis of N404, recalled here.
Contract B-K_0 to a root. The quotient is 2-connected; deleting
the root and a vertex cannot disconnect the region around C_0
because C_0 minus one vertex is connected and B has no cutvertex.
A two-cut therefore gives a non-root clean side. The rooted
admissible-path theorem of
[Gao–Huo–Liu–Ma](https://arxiv.org/abs/2008.09783)
then gives two routes differing by one or two between the two
boundary vertices. The boundary vertices also each see the
giant component of B after deleting them (2-connectivity), and
the side has O(t) vertices. If there is no two-cut, a nonseparating
induced cycle avoiding the quotient root exists by the
[Tutte theorem stated by Lyngsie–Merker, Theorem 1.4](https://arxiv.org/abs/1904.05076).
In B its complement is connected and each vertex on it has an
outside neighbor. Find its link ranks to the three libraries by
Menger's theorem. Any small capacity cut deletes at most two
vertices X plus at most 2-|X| libraries. If the cycle minus
X meets the giant component of B-X, an unblocked library
reaches it by expansion from its large private tree. If rank
three fails, a clean two-cut side follows instead: any small
side touching a defective vertex was excluded from K_0. For
the two-cut rooted switch the same check with only one deletion
gives rank at least two and feasibility for both prescribed roots.
All library growth conditions hold when alpha S dominates
D0+q0+1, since each library's surviving tree has >=S/2 vertices.
In the rank-three cycle case every cycle vertex is individually
linkable. Two elements that do not link simultaneously are
parallel in the linkage matroid (or prove transitivity by one
flow augmentation). For odd length 2a+1, the graph of distance-a
pairs is connected; for even length 2a, the distance-(a-1) pairs
have at most two components. With at least three parallel
classes some such pair is linkable and has arc difference 1 or 2.
In either case the switch core Q has q0=O(s t) vertices, and
each rooted passage's external start has the large B-Q
component required in Section 1. We have two distinct libraries
and link total length O(s t^3) by that section.

Take l0 above larger than this length bound (it is independent
of S,D0) and of the fixed small cutoff. Library vertices are
never used except one first contact per selected library; remove
all external link vertices from the backs of the selected trees,
retaining the contact. Re-root the remaining tree at that contact;
it still has at least S/2 reachable vertices and radius O(s t).
Trim to floor(S/2). Every option of the switch uses only its
internal core and selected stems, and both external arms have
now the same capacity. Candidate trees and the complete switch
pool are forbidden during all subsequent discovery; no paper
bound requires storing certificates.

## 3. Separate short connector budgets from long connector budgets

Let d=Theta(s t) bound all normally pruned core diameters and let
K be a sufficiently large constant times d. Use 3K distinct switch
pools from Section 2, at small tree size S_s=Theta(d^4 t) with a
sufficiently large coefficient. Use one more disjoint small BFS
tree as the common start junction A. The total size of these
pools is w=O(K S_s)=O(s^5 t^6), so the discovery budget in Section 2
is O((w+S_s)s t^2+s t)=O(s^6 t^8). A sufficiently large coefficient
in n >= C_0 s^6 t^8 ensures it. It also ensures S_s exceeds the
minimum library requirement Theta(s^2 t^5). In particular all
these pools can be selected disjointly. The later large trees
do not participate in the production of switch pools.

For a given even q, choose four giant trees T_1,T_2,T_3,B of size
S_l=Theta(q(d+1)t) with sufficiently large coefficient. Use
ordinary pruning in G successively deleting the earlier pools
and each whole previously chosen giant tree before selecting
the next, so all pools are disjoint. No 2-connected block or
defect-clearing lemma is needed here. This requires
w+4S_l <= a sufficiently small constant times n/t, ensured by
q <= c n/(s t^3). The four trees can be trimmed BFS trees of
radius O(d).

Short phase. Construct the three chains from A through K switches
each to the corresponding T_j, using only short core connectors.
Fix the shorter choice as each switch's baseline. The **short
connector** deletion budget Q_s=Theta(d^2) suffices, since there
are O(K) connectors of length O(d). The longer stems and switch
cores do not count toward Q_s; they remain protected across this
phase and have total size O(K s t^3)=O(d^4). On each relevant
tree protect the ancestor-closed prefix above descendant mass
floor(|T|/(16 Q_s)). Such prefixes each have O(Q_s d) vertices
by disjointness of descendants at each depth. Their total is
O(d^4), including the four giant-tree prefixes. Protect all
cores/stems too. Ordinary pruning with these prefixes and early
connector vertices forbidden removes O(t d^4) vertices in total,
smaller than a fixed small fraction of the small arm size by
the choice of coefficient in S_s. Outside-prefix deletions
destroy at most a sixteenth of each arm's reachable mass.
A short connection between arms is obtained by following each
tree from its root to the first point of the pruned core and
joining the contacts by a shortest route inside the core. The
paths along the disjoint trees meet the core only at the contacts.

For A and each T_j stop the joining path at the last prefix
vertex on its tree path from root to core, not necessarily the
tree root. The connector now touches that prefix only at its
endpoint. For each T_j this yields one contact x_j; A has three
contacts and B has none yet. Short connectors are internally
disjoint and no connector touches any other protected prefix
except its designated ends. The union of routes within each
short chain and all its alternatives is frozen. Each low-state
short chain has total length O(K(s t^3+d))=O(s^2 t^4).

Long phase. From each giant tree delete the short connectors'
used vertices **outside its short prefix**; keep the prefix and
its contact x_j (for B, keep any chosen root). The surviving
component containing the prefix retains at least 15/16 of
the tree. Reroot at x_j or the chosen root of B, respectively.
The radius remains O(d). This cleaning step removes all
short-connector vertices in these trees except for their
one allowed contact: the short paths never used the interiors
of protected giant prefixes. The remaining giant trees also
miss the other short chain cores/stems because all pools were
initially disjoint.

Protect their new prefixes above descendant mass
floor(|T|/(64 q)), and protect all short chains and their
alternate choices, together with the start junction prefix.
Only A's short prefix is frozen, not its entire tree, since
the final junction path stays in that prefix. There are four
giant prefixes, so the protection budget is
O(q(d+1)+d^3)=O(q(d+1)) for
q >= C s^2 t^4. This is the key separation from the earlier
budget O(q d^2). With at most 4q growing-route and used
connector vertices also forbidden, the complement is at most
O(t q(d+1)), a small fraction of S_l. Each unused arm still
reaches the core avoiding old paths, since outside-prefix
deletions harm at most 1/16 of its mass. The same holds for
B's tree, with old terminal contacts protected.

For each j, grow one long connector beginning at x_j. Enter
the current core on the first-hit route along its tree. Remove
the current endpoint explicitly, prune to a nested core, and
append a shortest path inside the previous core to the first
point of the next; the increment is in [1,d]. At a suitable
stopping threshold, close with a short core route to B's
first-hit arm path, ending at its first B-prefix point, not
entering the prefix further. This fits the total open
chain length just below a target q/2-4d, with O(d) additional
shortfall. The 4d buffer is an upper bound on the sum of
the two junction prefix diameters (increase the fixed
coefficient if necessary). The lower bound on q
allows this after each fixed short chain. Explicit deletions
and finalized connector vertices never exceed 4q, because a
whole fitted chain uses at most q/2 edges, and each partial
extension is below that bound including its one-step overshoot.
Prunings are measured from the graph with all protected and old
used vertices removed, so nested stages preserve the bound.

Give each open chain the parity of its length plus the rooted
tree depths of its A and B contacts. Two of the three parities
match. Closing those two chains uses the two unique junction
prefix paths. In a rooted tree distance has the same parity as
the sum of depths, so this forms an even simple cycle with
shortfall O(d); it is simple because the chain interiors are
disjoint and their contacts are their only meetings with the
junction prefixes. Coincident contacts are allowed, with
zero-length junction path. The selected chains together have
2K independent switches, whose longer choices add one or
two; pair unit increments. Thus every even increment through
at least 2K-1 is available, covering the shortfall for K large
enough compared to d. This realizes q exactly.

## Formalization and next obstacle

The precise Lean target uses integer T as an inverse *edge*
expansion bound, n >= N, s=Nat.log2(2*n)+1, q even,
C*s^6*T^8 <= n, C*s^2*T^4 <= q, C*q*s*T^3 <= n, and a
SimpleGraph.Walk cycle length q. Degree bounded by D turns the
edge and vertex conventions into each other up to constants.
For the power-of-two conclusion one can increase C_0 so
2*C^2*s^6*T^8 <= n. The exact graph target is not kernel-checked.
The return to full #64 requires a new way to force a suitably
expanding nearly full-degree region when uniform expansion
falls below this threshold. Existing sparse-cut decomposition
only yields a boundary budget comparable to its expansion
threshold, not the much smaller clean-shore budget above.

Author-side Lean checks passed for the directed quotient lift
(`quotient_link_sum_budget`: each component charged once),
the finite sum boundary charging estimate
(`sum_small_component_charges`), and the power-of-two numerical
interval (`weak_interval_has_dyadic`). The first two use only the
three standard axioms and the last only propext and Quot.sound.
The exact weak-expansion proposition elaborates but is unproved.

- `WeakExpansionTarget.lean`: the precise target and the verified dyadic interval lemma.
- `QuotientLinkBudget.lean`: verified directed quotient expansion, finite sum charging, and truncation at the first physical terminal.
- `ComponentBudget.lean`: verified charge of the small components of an actual induced graph after vertex deletion to the degrees of the deleted vertices, plus the resulting sufficient condition for a component larger than half the original order.
