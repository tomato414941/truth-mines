# Closed 3-manifold companions of simplicial 3-spheres

**Early draft. No conjecture is proved or refuted.** The target is to produce a
simplicial 3-sphere and a nonisomorphic connected closed combinatorial
3-manifold with the same facet–ridge graph. Two spheres would refute the
dimension-three case of Kalai's conjecture; a nonspherical companion would
answer Ceballos–Doolittle's Question 7.6.

- [`Target.lean`](Target.lean) specifies the exact existence statement as
  `TargetConjecture : Prop`. It uses the actual barycentric realizations,
  spherical vertex links, and adjacency by a common triangular face.
- [`PortBlock.lean`](PortBlock.lean) proves that a particular 15-tetrahedron
  complex has the two specified nine-cycles in its facet–ridge graph, that
  their arm exchange is a graph automorphism, and that no vertex bijection
  realizes it. The obstruction is a common vertex on one nine-cycle and
  no common vertex on its image. This is an **open** complex, not a closed
  counterexample.

## The open block

The first nine tetrahedra are the cyclic consecutive-four solid torus. One can
first take the stacked chain of nine tetrahedra on twelve consecutive labels
and then identify its two disjoint end triangles by translation. The end
triangles have opposite induced orientations under this identification, so
this is the orientable solid torus. The six additional tetrahedra are the join
of the edge `{2,3}` with the path `5–9–10–11–12–13–0`. This is a ball glued
along the two adjacent boundary triangles `{2,3,5}` and `{0,2,3}`. Their
union is a disk; the five interior path vertices are fresh, so there are no
additional intersections. This topological description is an argument,
not part of the kernel checks in `PortBlock.lean`.

## Strategy and missing step

Construct a handlebody containing this block, with a dual-graph automorphism
restricting to the proved arm exchange and fixing the owner of every
boundary triangle. The owner is the unique interior tetrahedron incident
to that boundary triangle. Such an automorphism can be extended by the
identity across a complementary handlebody in a standard splitting of
the 3-sphere. A triangulated collar with fresh inner vertices can make the
gluing a genuine simplicial complex rather than identify unrelated old
faces or edges.

The endpoint intersection in early review was real. It is handled by two
fixed-owner wedges, before any disjoint connector is considered. Add
`{3,5,6,9}` across `{3,5,6}` and `{3,5,9}`, and add `{0,2,8,13}` across
`{0,2,8}` and `{0,2,13}`. The opposite edges `{6,9}` and `{8,13}` were
absent, so each is a genuine attachment of a tetrahedron along a boundary
disk. Each new owner is fixed because the exchange swaps the two old owners
to which it attaches. [`EndPorts.lean`](EndPorts.lean) verifies preservation of
the graph marking and of nonlifting, and exhaustively lists the ten remaining
paired exposed ports and checks that each pair is disjoint. The ports in
different pairs need not be mutually disjoint; any future attachment must
track its new faces, and also avoid additional intersections with the
existing complex.

The remaining construction problem is to close the paired, nonadjacent
exposed triangles on the exchanged arms. A sufficient device is a ball that can
be attached along two disjoint triangular disks: the induced graph
exchange swaps their owners, fixes every other exposed owner, and the
attachments have no unintended intersections. This would turn each
paired port into a handle attachment while making its remaining
boundary ports fixed. One can also use a multiport replacement. A matched
triangular-prism attachment followed by a boundary flip can align one
frontier adjacency, but does not align the whole boundary. No full
connector or closure is claimed here. The particular handlebody closure
and stellar tagging below would give two spheres, so it addresses the
sphere-only conjecture. It would not answer Question 7.6 without a separate
proof that the companion is nonspherical.

To turn a closed marking into a pair even when both closed underlying
complexes would otherwise coincide, assign distinct tags to the original
tetrahedra by iterated facet stellar subdivisions and copy the tags via
the nonlifting graph map. Here is one way to make the tags recoverable.
Give each tetrahedron a full four-branching subdivision tree of the same
maximum depth, choosing distinct numbers of leaves. A stellar subdivision
replaces one graph vertex by a four-clique, one external edge at each
child. Before the last round of contractions, each original tetrahedron's
region is still subdivided, and every remaining tetrahedron in that
region has at most one edge leaving it. Between two original regions
there is at most one edge. Thus a four-clique cannot cross original
regions. The same argument within each subdivision tree shows that its
four-cliques are the bottom groups of four children. Contract all such
groups simultaneously, repeating for the common depth. The contraction
is also the inverse simplicial stellar subdivision on those groups:
the four tetrahedra have exactly the new stellar vertex in common.
A simplicial isomorphism of the two decorated complexes would therefore
recover the original tetrahedra, respect the distinct tag sizes, and
induce the original nonlifting marking.

## Closest prior work

- [Ceballos and Doolittle (2025)](https://doi.org/10.1007/s00454-025-00733-6),
  §6 gives the marked-automorphism/stellar-subdivision strategy for
  surfaces, and §7 asks the closed-companion question.
- [Yang (2025)](https://arxiv.org/html/2401.04220v2#S5) gives reconstruction
  within the shellable-sphere class. Building two shellable balls by
  boundary attachments and then coning their boundary spheres stays in
  that class; it is not a route to two nonisomorphic spheres.
- [Doolittle (2018)](https://arxiv.org/html/1809.00662v2) provides
  non-star Perles pieces, including planar ones. Their singular
  pieces are not substitutes for the closed combinatorial-manifold
  witnesses required here.
