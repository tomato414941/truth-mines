# Smooth complex matrix calculus

For actual finite complex matrices with entrywise regularity:

* [Basic.lean](Basic.lean): `contDiffAt_det`, `contDiff_det` use the native determinant expansion and finite products. `contDiffAt_inv_entry`, `contDiff_inv_entry` use smooth inversion in the matrix normed algebra, requiring nonzero determinant, and extract the actual entries. The scalar of differentiation can be real or complex.
* [Manifold.lean](Manifold.lean): `contMDiffAt_det` and `contMDiffAt_inv_entry` compose the ordinary calculus with the native finite-product chart map.

These are direct shared versions of the previously repeated determinant, cofactor and inverse-entry arguments in the theta-kernel/Chern/obstruction proofs. The real-coordinate Lorentzian matrix calculus is not modified.
