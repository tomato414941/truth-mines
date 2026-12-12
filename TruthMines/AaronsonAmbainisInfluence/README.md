# AaronsonAmbainisInfluence

Lean 4 formalization of influence bounds, fractional-certificate matrix theorems, and barrier /
refutation results around the **Aaronson–Ambainis Conjecture** on the Boolean hypercube `Cube n = Fin n → Bool`.

## Contents

1. **`Core.lean`**: hypercube expectation, variance, covariance, `L_2` and `L_1` coordinate
   influences (`inf2`, `inf1`, `totalInf2`, `totalInf1`, `boolInf`, `maxInf2`, `maxBoolInf`),
   two-sided and one-sided fractional certificates (`IsRowCertificate`, `IsOneSidedCertificate`),
   Walsh–Fourier expansion, Parseval identity (`parseval_variance`), influence Fourier formulas
   (`inf2_fourier`, `totalInf2_fourier`), and the Poincaré inequality (`poincare_inequality`).
2. **`SharpVarianceAndDegreeBarriers.lean`**:
   - **Sharp degree-1 influence bounds** (`degree_one_sharp_influence_bound`,
     `row_cost_degree_one_sharp_bound`): `Var(f)^2 ≤ max_j Inf_j(f)` and
     `Var(f)^2 ≤ (K / 2) * max_j Inf_j(f)` for degree-`≤ 1` functions `f : Cube n → [-1, 1]`.
   - **Variance-exponent barrier `α ≥ 2`** (`linearAvg_variance`, `linearAvg_maxInf2`,
     `linearAvg_rowCertificate`, `variance_exponent_lower_bound`): any universal bound
     `max_j Inf_j(f) ≥ c * Var(f)^α / d^β` must satisfy `α ≥ 2`.
   - **Degree-dependence obstruction** (`majOdd_variance`, `majOdd_inf2`,
     `majority_degree_dependence_obstruction`): odd Majority `Maj_{2k+1}` has `Var = 1` while
     `Inf_j(Maj_{2k+1})^2 ≤ 1 / (2k + 1)`.
3. **`FractionalCertificateInfluenceTheorem.lean`**:
   - **Agreement-matrix non-singularity** (`agreeMat_det_ne_zero`,
     `agreeMat_subcube_replacement_ne_zero`): the multivariate agreement matrix `M_{xz}` over any
     separating set `J` has nonzero determinant, and remains nonzero under arbitrary subcube-closed
     row replacements.
   - **OSSS covariance inequalities** (`osss_total_inf1_bound`, `osss_total_inf2_sq_bound`):
     `|Cov(p, h)| ≤ (1 / 2) * totalInf1 p` and `Cov(p, h)^2 ≤ (n / 4) * totalInf2 p` for any
     bounded `h : Cube n → [0, 1]`.
4. **`TribesAndCertificateBarriers.lean`**:
   - **Refutation of Lovett–Zhang Conjecture 37** (`tribes_false_prob_bounds`,
     `tribes_maxBoolInf_le`, `tribes_linf_distance_ge`, `lovett_zhang_conjecture_37_refuted`):
     Ben-Or–Linial `tribes w` has `1 / 4 ≤ Pr[tribes w = false] < 1 / 2`, `L_∞`-distance at least
     `1 / w` from `conv(tribes⁻¹(0))`, and exponentially small `maxBoolInf ≤ 2 / 2^w`.
   - **One-sided certificate obstruction** (`bls_one_sided_obstruction`,
     `bls_one_sided_certificate_size`): Bansal–Lovett–Sinha `oneSidedTribes k` (`k ≥ 2`) has
     `1 / (2k) ≤ Pr[f = true] ≤ 1 / 2`, one-sided certificate size `≤ k`, and `maxBoolInf ≤ 2 / 2^k`.
   - **Degree-2 Chebyshev boundedness** (`chebyshev2Avg`, `chebyshev2Avg_bounded`).
5. **`Questions.lean`**: `#frontier` registration of the three settled theorem packages
   (`DegreeOneSharpAndVarianceExponentBarrier`, `OSSSAndAgreementMatrixInfluenceTheorem`,
   `TribesAndOneSidedCertificateBarriers`) and two open conjectures
   (`AaronsonAmbainisOptimalVarianceExponent`, `RowCostVarianceExponentTwo`).

## Verification

All modules compile cleanly against pure-kernel Lean 4 (`v4.35.0`) with zero `sorry`, zero
`native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.
