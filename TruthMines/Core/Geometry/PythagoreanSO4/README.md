# Dense Pythagorean rotations in four dimensions

This package gives the explicit rational generator of a dense subgroup of
the native Mathlib group `Matrix.specialOrthogonalGroup (Fin 4) ℝ`.
It is a finite-dimensional geometry result, independent of any particular
measure, gauge action, or limiting argument.

* `Plane` proves the matrix multiplication, determinant, and orthogonality
  identities for an actual coordinate-plane rotation. In particular
  `pythagoreanRotation_lattice` proves the exact mesh-five lattice
  inclusion for the rotation with cosine 3/5 and sine 4/5.
* `CircleDensity` proves that (3+4i)/5 has infinite order: a root of unity
  and its inverse are algebraic integers, but their sum 6/5 is not.
  `denseRange_pythagoreanCircle_zpow` then applies the standard irrational
  circle rotation density theorem already in Mathlib.
* `Generation` proves `SO4_le_of_planeRotations` by actual Givens
  elimination of the six entries below the diagonal. The orthogonal
  columns and determinant one force the remaining diagonal matrix to
  be the identity.
* `Density` proves `rationalPlaneMonoid_topologicalClosure`: the exact
  rational rotations in the coordinate planes generate a dense subgroup.
* `Hypercubic` shows that even coordinate permutations conjugate the
  single designated plane rotation into every coordinate plane. The
  final theorem `hypercubicPythagoreanMonoid_topologicalClosure` gives
  density using just this rotation, its inverse and the even permutation
  matrices. `continuous_eq_of_hypercubicPythagoreanWords` promotes equality
  of any continuous observation on these words to equality on SO(4).

All generator matrices, products, topology, and lattice vectors use the
ordinary real matrix and integer coordinate types. No assumption of
rotational invariance, measure matching, or convergence for a physical
model is introduced.

## Classical sources

The column elimination in `SO4_le_of_planeRotations` is the
four-dimensional specialization of the Givens QR method:
W. Givens, *Computation of Plane Unitary Rotations Transforming a General
Matrix to Triangular Form*, SIAM Journal 6 (1958), 26–50,
[DOI:10.1137/0106004](https://doi.org/10.1137/0106004).
See also Golub and Van Loan, *Matrix Computations*, third edition,
Algorithm 5.2.2 (Givens QR).
The irrational rotation step uses the classical Kronecker density theorem,
through Mathlib's `AddCircle.denseRange_zsmul_iff`. The explicit arithmetic
criterion is proved above by integrality, not a numerical angle test.
