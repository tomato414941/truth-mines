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

`ComplexTori/DualLattice.lean` defines the dual lattice
`L̂ = {v | E(v, L) ⊆ ℤ}` of a Riemann form via Mathlib's
`BilinForm.dualSubmodule` and proves that `E` is nondegenerate,
`L ⊆ L̂`, `L̂` is a discrete full lattice spanned by the dual basis,
the bidual is `L`, the Gram determinant `d` satisfies `d • L̂ ⊆ L`,
and a principal marking forces `L̂ = L`. The identity of `V` descends
to a surjective analytic map `V ⧸ L → V ⧸ L̂` of the actual quotients
with finite kernel (the lattice-level polarization isogeny).

This development states the period theorem for a marked lattice. It does
not assert the algebraicity of the torus, existence of a polarizing line
bundle, the identification of `V ⧸ L̂` with the dual abelian variety
`Pic⁰`, or any Hodge-cohomology theorem.

Reference: Birkenhake and Lange, *Complex Abelian Varieties*, Ch. 4, §2,
"The Riemann Relations."
