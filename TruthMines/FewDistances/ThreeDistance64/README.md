# Three distances in real three-dimensional normed spaces

**Draft specification.** [`Questions.lean`](Questions.lean) defines the target
proposition `ThreeDistance64Statement`. It does not prove or assume it. The new
statement and the complete proof plan have not been checked in Lean.

## Scope and benchmark

The target is the upper-bound part of [Swanepoel's conjecture, Conjecture 1](https://arxiv.org/abs/0712.0953)
at dimension three and at most three nonzero distances (also
[Conjecture 15 in the later survey](https://arxiv.org/pdf/1702.00066#page=29)).
A finite set in an arbitrary real normed space of dimension three is to have
at most 64 points if every unequal-pair distance belongs to a palette of
cardinality at most three. Unused palette entries do not affect the assertion.
The grid $\{0,1,2,3\}^3$ attains 64 in the maximum norm; the draft makes no
classification claim about equality in other norms or about other dimensions.

The sharp two-distance case in [PR #853](https://github.com/tomato414941/truth-mines/pull/853)
is a distinct, completed result, not a result of this draft. A
[2005 workshop report by Füredi, p. 947](https://publications.mfo.de/bitstream/handle/mfo/2891/OWR_2005_17.pdf?isAllowed=y&sequence=1#page=23)
says that the conjectured bound has been proved in dimension three, but does
not identify a proof there. Swanepoel's subsequent survey cites that report
and does not list the general three-dimensional case among the proven cases.
This discrepancy calls for review; no priority claim is made.

## Existing verified ingredients

These are results already on `main`, not new verification in this draft.

- [The equilateral cap eight](../LargeRatio/CubeEight.lean) and
  [the planar cap four and six-equilateral parallel partition](../LargeRatio/SixGeometry.lean)
  provide the small geometric inputs.
- [Maximal transversals and affine support comparisons](../SharpThree/Barycentric.lean)
  provide the coordinate machinery. The omitted group here has up to two
  internal distances, so the existing equilateral-omission theorem cannot be
  used unchanged.
- [The Gaussian marginal inequality](../../Quantization/Prekopa.lean)
  can supply the compact packing estimates on bounded sets by positive
  cutoffs and a fixed density comparison; no new dependency is proposed.

## Proof plan

1. Reduce to 65 points and, after the at-most-two-distance case, normalize
   the three distances as $1<b<c$. For a partition into small cells, expand
   each cell by weighted differences of its points. Norming functionals
   bound the contraction across cells. Packing disjoint neighborhoods rules
   out the non-ultrametric cases and leaves $b>2$ and $c>2b$.
2. In a remaining outer cluster, an equilateral pentad at either internal
   scale would put the exterior points on a projected chain. The two-apex
   supports and finite Helly give a common transverse order. Bound the
   chain's turns using the signs of determinants at a finite list of axes.
   This rules out the pentad and leaves at most four sites of four points
   each in every outer cluster.
3. Use the six-equilateral parallel partition to exclude six or more outer
   clusters. For five, select a maximal-volume four-cluster transversal.
   Support inequalities and the permitted exchanges force the omitted
   cluster to be a singleton and the other four to have 16 points each.
4. Translate the occupied sets away from their cluster centroids when the
   resulting displacements are bounded by one. The remaining ratio gives a
   projected polygon of the three base clusters. Check pair noncollision
   on the axis segments used by the angular argument, then use the radial
   order, the cross-edge count and turn bounds to exclude its 48 edges.

The open formal work is the packing comparison, the new support and
projection lemmas, and the two final counts joined to the unrestricted
statement. The draft seeks feedback on statement fidelity, reuse and the
literature; it does not claim a checked solution.
