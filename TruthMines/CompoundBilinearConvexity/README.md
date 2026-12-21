# Real compound-bilinear containment

Kovačec asked about a bilinear strengthening of the Marcus–de Oliveira determinant problem in order four. It replaces products of eigenvalues by arbitrary subset coefficients. For a unitary matrix `U`, write `C(U)[I,J] = |det U[I,J]|²` when `|I|=|J|`, and zero otherwise. Each permutation acts on all subsets by taking their images.

## Verified result

In **every dimension at least five**, some real orthogonal `U` and two real integer-coefficient subset vectors `x,y` satisfy

```
xᵀ C(U) y = -711960/2401 < -296 ≤ xᵀ P(σ) y    for every permutation σ.
```

The fixed matrix is a rational five-by-five block plus the identity. Permutations are not required to preserve the block: the proof collapses all outside images to one symbol and proves the lower bound under the remaining injectivity constraints. Both the minors and the final real convex-hull nonmembership are evaluated in the Lean kernel, without an external certificate. See [Boundary.lean](Boundary.lean), theorem `real_bilinear_exterior`. In [StandardWitness.lean](StandardWitness.lean), `compoundPair_witness` and `permutationPair_witness` identify the sparse evaluation with the full subset sums, and `exists_unitary_not_real_bilinear_support` exhibits a matrix satisfying both unitary identities and failing the unrestricted all-real test in each such dimension.

## Comparison and scope

- [Kovačec, *The Marcus-de Oliveira conjecture, bilinear forms, and cones* (1999)](https://doi.org/10.1016/S0024-3795(97)10004-0), Main Theorem and equation (4), obtains the real-first conclusion at a particular order-four unitary and a negative *complex–complex* result for every nonclassical order-four unitary. The paper expressly does not conjecture the higher-dimensional case.
- [Liu, *Directional coupling and principal-minor convexity in order four*](https://doi.org/10.5281/zenodo.24529711), Theorem 1.1, matches the complete singleton marginal and an arbitrary real direction of the pair-partition marginal in order four. Together with the order-four subset-action decomposition, this gives the positive real-first comparison. We do not claim the four-dimensional conclusion as new.
- [Merikoski–Virtanen (1989)](https://www.sciencedirect.com/science/article/pii/002437958990709X) discussed the full compound representation. [Drury (1992)](https://www.sciencedirect.com/science/article/pii/002437959290296M) gave a four-dimensional counterexample to that unprojected condition. It does not refute a single real bilinear support test.
- Liu's primary manuscript can also be read [directly, Thm. 1.1, p. 2](https://zenodo.org/api/records/24529712/files/Directional_Coupling_20261027.pdf/content).
- Failure of the unprojected common-weight conjecture is not by itself a real scalar separator: the order-four positive result distinguishes the two properties. The witnesses above do not disprove Marcus–de Oliveira or the generalized Hermitian Schur–Horn conjecture, whose coefficient vectors have spectral-product restrictions.

## Identity stabilization: exact support equivalence

[RankBudget.lean](RankBudget.lean) proves the exact type [`RealStabilizationRankBudget`](Questions.lean), in fact for **every complex square matrix**, not just unitaries. Adjoining `r` identity coordinates turns a single real bilinear support test into the sum of `2^r` old real outer products in each degree, compared against **one shared permutation**. This is an equivalence of tests, not a claim that every successive rank budget is strictly stronger.

[CompoundIdentity.lean](CompoundIdentity.lean) proves the spectator-minor identity from actual determinants, including unmatched spectator subsets of equal total size. [SubsetSlices.lean](SubsetSlices.lean) splits arbitrary ambient coefficient vectors into their `2^r` slices. Conversely, the finite-family perturbation in [Stabilization.lean](Stabilization.lean) and [PermutationFace.lean](PermutationFace.lean) adds a large singleton marker and forces every added label to be fixed by a maximizing permutation.

With one added coordinate, [ComplexSupport.lean](ComplexSupport.lean), theorem `one_identity_iff_complex`, identifies the stabilized real support test with membership of **every original complex bilinear payoff** in the real convex hull of the complex permutation payoffs. The two old real outer products are the real–real and imaginary–imaginary terms in the real part of a complex pairing; all phases and separation in the complex plane give convex containment. Thus Kovačec’s published order-four complex obstruction at every unitary outside the common-permutation hull gives a real obstruction after adjoining one identity coordinate. The abstract transfer and the explicit witnesses above are proved here without assuming that published result.

## Reproduction

```sh
lake build TruthMines.CompoundBilinearConvexity.StandardWitness TruthMines.CompoundBilinearConvexity.ComplexSupport
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/CompoundBilinearConvexity/*.lean
```
