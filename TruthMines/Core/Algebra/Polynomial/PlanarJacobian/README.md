# Planar Jacobian algebra

The bivariate polynomial and polynomial-Laurent infrastructure shared by
the existing planar Jacobian result packages.

- [Basic](Basic.lean): the native two-variable coefficient, bracket and
  Keller-pair vocabulary on Mathlib's multivariate polynomials.
- [Calculus](Calculus.lean): coordinate, additive, Leibniz, composition
  and power formulae for the polynomial bracket.
- [LaurentDefinitions](LaurentDefinitions.lean): the existing actual additive
  monoid algebra K[x±¹,y], its partial derivations, bracket and weighted
  homogeneous forms, cross-product face endpoints, and coordinate shears.
- [LaurentWeightedAlgebra](LaurentWeightedAlgebra.lean): monomial/coefficients,
  derivation and bracket calculus, universal endomorphism chain rule,
  the injective polynomial embedding and extraction, weighted leading-form
  multiplication, Euler and dehomogenization identities, plus the ordered
  endpoint comparison theorems of Guccione–Guccione–Valqui, arXiv:1401.1784.

The generic algebra uses the original Mathlib-backed types and proof
implementations. Problem-specific polygon regions, the Joseph and
central-theorem results, and exclusion arguments remain in their
respective result packages. No new result is claimed by this relocation.
