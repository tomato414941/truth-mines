# BSD comparison over number fields

The definitions use the existing all-place continuous Galois cohomology, intrinsic adelic Tamagawa measure, number-field canonical heights, and Mathlib's Hasse–Weil Euler product. There is no assertion of the unsolved Birch and Swinnerton-Dyer conjecture.

## Verified arithmetic comparisons

- **Model invariance:** `strongBSD_variableChange_iff` in `ModelInvariance.lean` and `bsdLeadingTerm_variableChange` compare arbitrary rational Weierstrass models, without a global minimal equation.
- **Restriction and quadratic decomposition:** `finite_pointSha_of_le`, the maps `pointShaQuadraticSplit` and `pointShaQuadraticCombine`, `finite_pointSha_quadraticBaseChange_iff`, and `pointShaN_quadraticBaseChange_odd_equiv` implement restriction/corestriction on the actual global-to-local Sha kernel. The two compositions are doubling, giving all odd torsion and odd-primary comparisons.
- **Degree-two isogenies:** `numberFieldNeronTateHeight_twoIsogenyHom`, `card_range_twoIsogenyKummerHom_mul_dual`, `mordellWeilRegulator_twoIsogeny_kummer`, and `finite_pointSha_twoIsogeny_iff` prove the canonical height, dual Kummer index, regulator/torsion and Sha comparisons over number fields. These are the arithmetic ingredients of the classical isogeny comparison of BSD quotients. The theorem `exists_twoIsogeny_normalForm` proves that every original model with rational nonzero two-torsion admits the genuine normal form; `exists_twoIsogenySha_of_rational_twoTorsion` transports the two maps back to the arbitrary original curve.

The classical context for the last two comparisons is J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199, §1, in particular (1.25)–(1.29) and the corollary following Theorem 1.2 ([DOI](https://doi.org/10.1515/crll.1965.217.180)). These maps are also the restriction/corestriction and dual-isogeny constructions used in arithmetic duality.

## Normalizations and scope

The arithmetic height is relative to the number field: the pairing on the diagonal is twice the canonical height (the convention of `Heights/CanonicalHeight.lean` and `MordellWeil/Invariants.lean`). The intrinsic adelic measure includes the discriminant factor; at complex places it uses the invariant differential convention in `Adelic/AdicTamagawaVolume.lean`. The leading-term vocabulary uses `Nat.card`, which is zero on an infinite group; the StrongBSD predicate separately requires Sha finiteness.

The quadratic decomposition gives the Sha-rank identity in K. Ono and M. Papanikolas, *Quadratic twists of modular forms and elliptic curves*, [Lemma 3.1, p. 9](https://uva.theopenscholar.com/files/ken-ono/files/068.pdf#page=9), on odd torsion. The degree-two arithmetic corresponds to the descent and canonical-height ingredients described in Silverman, *Arithmetic of Elliptic Curves*, VIII §9 and X §§4–6. Cassels §1 is the context for comparison; this package does not prove the volume relation (1.26), the missing L-series comparison at all places, or an unconditional transfer of StrongBSD based on those additional theorems. No general BSD conjecture is asserted.

The Core meromorphic-and-holomorphic-at-one continuation predicate is deliberately not a restatement of the entire-analytic continuation predicate in the existing cyclic-cubic two-part BSD result. Its intrinsic adelic volume does not require a chosen global minimal Weierstrass model. No equivalence of those differently scoped result predicates is assumed.
