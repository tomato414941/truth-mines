# BSD comparison over number fields

The definitions use the existing all-place continuous Galois cohomology, intrinsic adelic Tamagawa measure, number-field canonical heights, and Mathlib's Hasse–Weil Euler product. There is no assertion of the unsolved Birch and Swinnerton-Dyer conjecture.

## Verified arithmetic comparisons

- **Model invariance:** `strongBSD_variableChange_iff` in `ModelInvariance.lean` and `bsdLeadingTerm_variableChange` compare arbitrary rational Weierstrass models, without a global minimal equation.
- **Restriction and quadratic decomposition:** `finite_pointSha_of_le`, the maps `pointShaQuadraticSplit` and `pointShaQuadraticCombine`, `finite_pointSha_quadraticBaseChange_iff`, and `pointShaN_quadraticBaseChange_odd_equiv` implement restriction/corestriction on the actual global-to-local Sha kernel. The two compositions are doubling, giving all odd torsion and odd-primary comparisons.
- **Degree-two isogenies:** `numberFieldNeronTateHeight_twoIsogenyHom`, `card_range_twoIsogenyKummerHom_mul_dual`, `mordellWeilRegulator_twoIsogeny_kummer`, and `finite_pointSha_twoIsogeny_iff` prove the canonical height, dual Kummer index, regulator/torsion and Sha comparisons over number fields. These are the arithmetic ingredients of the classical isogeny comparison of BSD quotients.

The classical context for the last two comparisons is J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199, §1, in particular (1.25)–(1.29) and the corollary following Theorem 1.2 ([DOI](https://doi.org/10.1515/crll.1965.217.180)). These maps are also the restriction/corestriction and dual-isogeny constructions used in arithmetic duality.

## Analytic interfaces and exact scope

`Definitions` supplies the model-independent BSD vocabulary. `AnalyticGerm` gives uniqueness of the meromorphic germ and leading-coefficient calculus. `ExtendedRegulator` packages the height and arithmetic factors with their actual determinant.

`QuadraticBaseChangeBsd` proves descent and regulator-free comparisons with **explicit** hypotheses of Hasse–Weil factorization and the indicated BSD assertions downstairs. `TwoIsogenyBsd` reduces the transfer of a given StrongBSD assertion, **assuming the L-series equality**, to an exact arithmetic comparison (`strongBSD_twoIsogeny_iff_kummerSha`, `exists_two_pow_strongBSD_twoIsogeny_iff_tamagawa`). It does not prove the complete Cassels local/global volume-ratio theorem (1.26), nor assert global analytic continuation or StrongBSD for arbitrary elliptic curves.

All modules have the shared namespace `TruthMines.Core.NumberTheory.EllipticArithmetic.BSD`.
