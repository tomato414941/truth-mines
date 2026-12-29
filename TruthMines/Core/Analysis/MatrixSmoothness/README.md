# Smooth matrix calculus

For actual finite matrices with entrywise regularity over a nontrivially normed
coefficient field (the field of differentiation can be different; inversion
requires complete coefficients):

* [Basic.lean](Basic.lean): `contDiffAt_det`, `contDiff_det` use the native determinant expansion and finite products. `contDiffAt_inv_entry`, `contDiff_inv_entry` use smooth inversion in the complete matrix normed algebra, requiring nonzero determinant, and extract actual entries.
* [Manifold.lean](Manifold.lean): `contMDiffAt_det` and `contMDiffAt_inv_entry` transfer the ordinary calculus through the native finite-product chart map.

These are direct shared versions of the previously repeated determinant,
cofactor and inverse-entry arguments in the theta-kernel/Chern/obstruction
proofs (real and complex differentiation of complex matrices).
[AnalyticMatrix](../../NumberTheory/Transcendence/Shared/AnalyticMatrix.lean)
concerns analyticity over a single field rather than arbitrary finite-order
or real smoothness of complex entries.
[ChernGramMetric](../../Geometry/Hodge/ChernWeil/ChernGramMetric.lean)
already uses native smooth inversion of whole Gram-matrix families.
The existing real setwise [coordinate calculus](../../Geometry/Lorentzian/CoordinateCalculus.lean)
and unrelated Yang–Mills determinant proof are not changed here.
