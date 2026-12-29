# Givens factorization and arithmetic density of SO(n)

These modules develop the classical rotation factorization and density
theorems for arbitrary finite dimension, using the native special
orthogonal groups over the reals and rationals. They also give an exact
finite generating set whose closure is SO(4), without using any
physical model or continuum-limit hypothesis.

* **Plane**: a coordinate rotation is the identity on the complement
  of its designated two axes and has the actual two-by-two rotation
  block on the plane. Its determinant is proved by a genuine
  finite-index equivalence with the block decomposition. The
  definition is compatible with ring-homomorphism entrywise maps.
* **Generation**: `exists_planeRotation_factorization` proves the
  full finite product factorization of a real determinant-one
  orthogonal matrix of dimension n, with at most n(n-1)/2 rotations.
  This is not a closure-only or fixed-dimension result: it produces an
  actual list of rotation matrices and its length bound. The proof is
  the Givens QR elimination, preserving prior columns, eliminating
  each row with its true matrix operation, and using the determinant
  for the final sign.
* **CircleDensity**: `circle_pow_ne_one_of_nonintegral_rat_trace`
  gives a general algebraic-integer obstruction to finite order of a
  unit circle element. In particular the exact 3/5 + 4i/5 element has
  infinite order, since its sum with its inverse is the nonintegral
  rational 6/5. The native irrational-rotation theorem gives density
  of the integer powers.
* **Density**: `generatedPlaneGroup_topologicalClosure` and
  `dense_generatedPlaneGroup` show that placing one infinite-order
  circle element in every coordinate plane generates a dense
  subgroup of SO(n). The group and its generated subgroup are native
  group types; the topology is induced directly from the existing
  orthogonal group topology in `OrthogonalHaar`.
* **RationalDensity**: `denseRange_rationalSOToReal` proves density of
  the genuine entrywise embedding of SO(n,Q) into SO(n,R), for every
  n. Each Pythagorean rotation is already defined over Q, so the
  finite products stay in the actual rational special orthogonal
  group, not merely in the set of approximate orthogonal matrices.
* **PermutationGenerators**:
  `permutationPlaneGroup_topologicalClosure` proves for every n ≥ 4
  that one infinite-order rotation and all even coordinate
  permutation matrices generate a dense subgroup. It reuses
  Mathlib's alternating-group multiple transitivity. Its
  four-dimensional exact rational specialization is
  `pythagorean_hypercubic_dense_SO4`, with
  `continuous_eq_of_pythagorean_hypercubic_SO4` as the continuous
  equality extension property. No inverse generator is inserted
  redundantly: inverses belong to the generated subgroup.

## Sources and scope

* G. H. Golub and C. F. Van Loan, *Matrix Computations*, third edition,
  Algorithm 5.2.2 (Givens QR); W. Givens, *Computation of Plane
  Unitary Rotations Transforming a General Matrix to Triangular
  Form*, SIAM 6 (1958), 26–50,
  [DOI:10.1137/0106004](https://doi.org/10.1137/0106004).
  The special orthogonal case and the exact list-length bound are
  `exists_planeRotation_factorization`.
* A. Sawicki, *Universality of beamsplitters*,
  [arXiv:1507.08255v3](https://arxiv.org/abs/1507.08255v3),
  Theorem 4: the infinite-order-angle case of the coordinate-plane
  universality theorem is `generatedPlaneGroup_topologicalClosure`.
  We do not claim the broader finite-order nonexceptional-angle case
  of that source. Mathlib's circle-density theorem
  `AddCircle.denseRange_zsmul_iff` is used directly.
* D. Ž. Đoković, S. Severini and F. Szöllősi, *Rational orthogonal
  versus real orthogonal*, Electronic Journal of Linear Algebra
  18 (2009), 649–673, Proposition 4.1 (density of SO(n,Q) in SO(n,R)):
  [paper](https://journals.uwyo.edu/index.php/ela/article/download/673/673/673).
  `denseRange_rationalSOToReal` gives this classical arithmetic
  density theorem via exact Pythagorean generators rather than the
  Cayley-transform proof in that source.

This is a foundation formalization, not a claim of new mathematical
results. The explicit 3-4-5 integrality argument also appears in
Tripodo, [Hexagon 2612.08968v1](https://hexagonmath.org/2612.08968v1),
§13. The present package proves native arbitrary-dimensional group
factorization and generation rather than relying on an assumed
density condition for any physical application. It does not identify
lattice measures, establish a limiting field theory, or assume any
rotational-invariance property of such a limit.
