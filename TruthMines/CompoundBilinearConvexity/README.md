# Real compound-bilinear containment

Kovačec asked about a bilinear strengthening of the Marcus–de Oliveira determinant problem in order four. It replaces products of eigenvalues by arbitrary subset coefficients. For a unitary matrix `U`, write `C(U)[I,J] = |det U[I,J]|²` when `|I|=|J|`, and zero otherwise. Each permutation acts on all subsets by taking their images.

## Verified result

In **every dimension at least five**, some real orthogonal `U` and two real integer-coefficient subset vectors `x,y` satisfy

```
xᵀ C(U) y = -711960/2401 < -296 ≤ xᵀ P(σ) y    for every permutation σ.
```

The fixed matrix is a rational five-by-five block plus the identity. Permutations are not required to preserve the block: the proof collapses all outside images to one symbol and proves the lower bound under the remaining injectivity constraints. Both the minors and the final real convex-hull nonmembership are evaluated in the Lean kernel, without an external certificate. See [Boundary.lean](Boundary.lean), theorem `real_bilinear_exterior`.

## Comparison and scope

- [Kovačec, *The Marcus-de Oliveira conjecture, bilinear forms, and cones* (1999)](https://doi.org/10.1016/S0024-3795(97)10004-0), Main Theorem and equation (4), obtains the real-first conclusion at a particular order-four unitary and a negative *complex–complex* result for every nonclassical order-four unitary. The paper expressly does not conjecture the higher-dimensional case.
- [Liu, *Directional coupling and principal-minor convexity in order four*](https://doi.org/10.5281/zenodo.24529711), Theorem 1.1, matches the complete singleton marginal and an arbitrary real direction of the pair-partition marginal in order four. Together with the order-four subset-action decomposition, this gives the positive real-first comparison. We do not claim the four-dimensional conclusion as new.
- Failure of the unprojected common-weight conjecture is not by itself a real scalar separator: the order-four positive result distinguishes the two properties. The witnesses above do not disprove Marcus–de Oliveira or the generalized Hermitian Schur–Horn conjecture, whose coefficient vectors have spectral-product restrictions.

## Stabilization target (not yet a compiled theorem)

[Questions.lean](Questions.lean) defines `RealStabilizationRankBudget` using all subsets, actual complex minors and genuine permutations. The exact target is that adjoining `r` identity coordinates turns a single real bilinear test into a sum of up to `2^r` old real outer products in each degree, in both directions. In one direction, slice the coefficient vectors by the subset of new coordinates. In the other, encode the outer products by those subsets and add an identical large singleton marking vector to both coefficients so that no permutation moving a marked coordinate can maximize. [Stabilization.lean](Stabilization.lean) verifies the simultaneous finite-family perturbation step. Identification of the compound and the marked permutation actions with their restrictions is in progress.

## Reproduction

```sh
lake build TruthMines.CompoundBilinearConvexity.Boundary
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/CompoundBilinearConvexity/Boundary.lean
```
