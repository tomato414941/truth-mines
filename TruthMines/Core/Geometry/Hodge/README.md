# Complex geometry and Hodge theory

Maintainer-approved Core foundation track: `hodge-abelian-geometry`.

## Complex tori

`ComplexTori/Periods.lean` uses Mathlib's discrete full lattices and actual
additive quotient groups. It proves that the projection to the torus is
a covering, provides the associated local charts, and proves that the
first half of a principal symplectic marking is a complex basis. The
input polarization is an integral alternating Riemann form compatible
with multiplication by `i`.

`RiemannPeriodForward` and `RiemannPeriodConverse` specify the two pending
directions. In normalized coordinates, the forward assertion requires a
symmetric period matrix, positive definite imaginary part, and the
induced topological quotient isomorphism. The converse constructs the
actual discrete full lattice and polarized marking. These propositions
are targets, not proofs; no holomorphic-atlas, Hodge-cohomology, or
algebraic line-bundle conclusion is claimed yet.

Reference: Birkenhake and Lange, *Complex Abelian Varieties*, Ch. 4, §2,
"The Riemann Relations."
