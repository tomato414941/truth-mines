# Cartesian facet–ridge graphs force simplicial joins

A connected finite genuine simplicial complex of fixed facet size, with every
ridge in two facets, has a unique corresponding join decomposition whenever
its facet–ridge graph admits a specified Cartesian factorization into two
connected graphs. The theorem requires actual simplices on vertex labels:
it does not concern a generalized face-pairing triangulation with repeated
or self-identified vertices.

[Main.lean](Main.lean) proves **cartesian_facets_split**. Given the marked
product coordinates, the simplex at coordinate pair is the disjoint union
of a simplex depending only on its first coordinate and one depending only
on its second. The two families are injective and unique; all labels used
by the first family are disjoint from all labels used by the second.
**first_factor_link** identifies each factor with the link of every opposite
factor facet. **split_factor_adjacency** identifies the factor facet–ridge
graph with the designated graph factor. Swapping the coordinates gives the
corresponding statements for the other factor.

For any mixed Cartesian square, each diagonal's opposite facets intersect
in at most two fewer vertices than a facet has. The adjacent intersections
then force both pairs of opposite facets to have the same intersection of
exactly that size. In particular, the vertex omitted in one coordinate
direction is unchanged across an adjacency in the other direction.
Connectivity makes the two sets of omitted vertices depend on just their
own coordinates. Every vertex of a facet is omitted in some adjacency,
and the two sets cannot overlap. These are the actual two factors, not just
a factorization of incidence counts.

## Local recognition

[Local.lean](Local.lean) proves a stronger premise suffices. Color the
dual edges in two directions, allowing a mixed two-edge path to be
exchanged across an induced square with matching opposite colors. No
Cartesian factorization or uniqueness of the square is assumed. A mixed
square transports the omitted vertex labels. Exchanging adjacent moves
orders any dual path with all moves of one color followed by all moves of
the other. Thus every pair of coordinate simplices actually occurs, and the
graph is a Cartesian product in the two given directions. The global
factorization theorem is an application of this local result.

This is the chordless two-class version of the
[relaxed square property](https://arxiv.org/abs/1407.3164).
On general graphs local square conditions can produce product-like
quotients rather than an actual Cartesian product. Here the genuine
simplex labels force the global product.

## Consequences and comparison

For a **closed combinatorial manifold**, nontrivial graph factors give
nonempty families of positive-sized faces. Each family is a proper face
link, hence a combinatorial sphere. Thus the manifold is itself a sphere:
it is the join of those two spheres. In particular a graph with such a
factorization cannot be shared by a genuine closed simplicial sphere and a
genuine nonspherical closed combinatorial manifold. This gives a
graph-theoretic exclusion relevant to [Ceballos–Doolittle, Question 7.6](https://doi.org/10.1007/s00454-025-00733-6).
The topological reading uses only the defining sphere-link property of a
combinatorial manifold; the exact Lean result is the join and link
factorization in the finite facet model.

In dimension three the factors have dimensions at most two, where marked
sphere reconstruction is known. Consequently specified graph isomorphisms
between two closed combinatorial 3-manifolds in this graph class lift
uniquely. An example family with unbounded edge-link lengths is the join
of two simplicial cycles of arbitrary lengths: the two types of edges
from the factors have degrees equal to the lengths of the opposite cycles.
This is not a claim for Cartesian-prime graphs.

The closest result is [Pfeifle–Pilaud–Santos, Theorem 2.3 and Corollary 2.4](https://arxiv.org/abs/1009.1499):
a simple convex polytope with a Cartesian-product graph is a product of
simple convex polytopes. By duality their result gives the join conclusion
in the polytopal sphere case. The theorem here removes convexity entirely;
it applies in particular without assuming the triangulated manifold is a
sphere, and derives the latter conclusion when the graph factors.
