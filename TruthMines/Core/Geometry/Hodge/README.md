# Complex geometry and Hodge theory

Maintainer-approved Core foundation track: `hodge-abelian-geometry`.

## Complex tori

`ComplexTori/Periods.lean` proves the forward Riemann period relations for
principally symplectically marked complex tori in every finite dimension.
The first half of the marking is a complex basis. Its coordinates give a
symmetric period matrix with positive definite imaginary part, and the
complex-linear change of coordinates descends to a continuous additive
equivalence, with continuous inverse, on the actual Mathlib quotients.
The file also gives the quotient covering, its charts, and compactness.

`ComplexTori/Converse.lean` proves that any symmetric period matrix with
positive definite imaginary part gives the actual discrete full period
lattice and an integral Riemann form with the required principal marking.

`ComplexTori/Atlas.lean` shows that chart transitions on the same quotient
are locally lattice translations. This gives the analytic Mathlib
manifold structure and proves that the period normalizer and its inverse
are analytic for these structures.

`ComplexTori/Hermitian.lean` proves that Riemann forms on a lattice
correspond bijectively to positive definite Hermitian sesquilinear forms
whose imaginary part is integral on the lattice, via
`H(u, v) = E(u, iv) + iE(u, v)` and `E(u, v) = Im H(u, v)`, with both round
trips the identity (`riemannFormEquivHermitianPolarization`). The Hermitian
side uses Mathlib sesquilinear forms
(`V →ₛₗ[starRingEnd ℂ] V →ₗ[ℂ] ℂ` with `LinearMap.IsSymm`).

This development states the period theorem for a marked lattice and the
Hermitian correspondence for its Riemann forms. It does not assert the
algebraicity of the torus, existence of a polarizing line bundle, or any
Hodge-cohomology theorem.

Reference: Birkenhake and Lange, *Complex Abelian Varieties*, Ch. 4, §2,
"The Riemann Relations," and Ch. 2, §1 and Ch. 4, §1 for the Hermitian
correspondence.
