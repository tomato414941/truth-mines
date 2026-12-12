# Rectilinear Crossing Number of `K_n`: Improved Upper Bounds for `n ∈ {74, 85, 94}`

This package establishes three pure-kernel Lean 4 upper-bound improvements on the rectilinear
crossing number $\overline{\mathrm{cr}}(K_n)$ (OEIS [A014540](https://oeis.org/A014540)), defined
directly over `Mathlib`'s planar convex hull (`convexHull ℝ`) as the minimum number of 4-element
subsets in convex position across all $n$-point general-position subsets $S \subset \mathbb{R}^2$.

## Summary of Results

| Order $n$ | Best Known Lower Bound | Previous Best Upper Bound | New Upper Bound (Lean 4) | Improvement | Theorem |
| --- | --- | --- | --- | --- | --- |
| $74$ | $425,980$ | $426,381$ | **$426,372$** | **$-9$** | `rectilinearCrossing_K74_le_426372` |
| $85$ | $752,217$ | $752,965$ | **$752,963$** | **$-2$** | `rectilinearCrossing_K85_le_752963` |
| $94$ | $1,135,377$ | $1,136,563$ | **$1,136,549$** | **$-14$** | `rectilinearCrossing_K94_le_1136549` |

### Prior-Art Baselines

- **$n = 74$**: Lower bound $425,980$ by Ábrego, Cetina, Fernández-Merchant, Leaños, and Salazar (*Discrete Comput. Geom.* 48, 2012, 192–215); upper bounds $426,419$ ([Fabila-Monroy & López, *JGAA* 18, 2014, 393–399](https://arxiv.org/abs/1403.1288)), $426,398$ ([Aichholzer's rectilinear crossing table](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $426,382$ (Chappell, `rcn-records`, 2026-08-04, recorded in [Leaps in Bounds certificate `rectilinear-crossing-74-upper-426381.yml`](https://github.com/daniel-munro/leaps-in-bounds/blob/main/certificates/rectilinear-crossing/rectilinear-crossing-74-upper-426381.yml)), and $426,381$ ([Leaps in Bounds `rectilinear-crossing-74`](https://leapsinbounds.org/constants/rectilinear-crossing-74/), 2026-12-07).
- **$n = 85$**: Lower bound $752,217$ (Ábrego et al., 2012); upper bounds $753,013$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $752,971$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $752,967$ (Leaps in Bounds, 2026-12-04), and $752,965$ ([Leaps in Bounds `rectilinear-crossing-85`](https://leapsinbounds.org/constants/rectilinear-crossing-85/), [certificate](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/rectilinear-crossing), 2026-12-11).
- **$n = 94$**: Lower bound $1,135,377$ (Ábrego et al., 2012); upper bounds $1,136,655$ ([Fabila-Monroy & López, 2014](https://arxiv.org/abs/1403.1288)), $1,136,586$ ([Aichholzer](http://www.ist.tugraz.at/staff/aichholzer/crossings.html), 2015-05-26), $1,136,571$ (Chappell, 2026-08-04), $1,136,568$ (Leaps in Bounds, 2026-12-04), and $1,136,563$ ([Leaps in Bounds `rectilinear-crossing-94`](https://leapsinbounds.org/constants/rectilinear-crossing-94/), [certificate](https://github.com/daniel-munro/leaps-in-bounds/tree/main/certificates/rectilinear-crossing), 2026-12-11).

## Architecture

- `PlanarCrossingFoundations.lean`: Defines planar general position (`GeneralPosition`), 4-point convex position (`InConvexPosition` via `convexHull ℝ`), and `rectilinearCrossingCount`, and proves the exact pairwise imbalance identity $8\,\overline{\mathrm{cr}}(S) = \sum_{(p,q) \in \mathrm{offDiag}(S)} D(S,p,q)^2 - n(n-1)(n-2)$ (`eight_mul_cr_eq_sum_imbalance_sq`).
- `AngularSweepCertificate.lean`: Formalizes an $O(n^2 \log n)$ pure-kernel `Nat` angular-sweep and binary radix-tree (`PTree`) certificate verifier `verifyNatSweepCert` and proves its soundness theorem `rectCrossingUpperBound_of_natSweepCert` without `native_decide`.
- `WitnessK74.lean`, `WitnessK85.lean`, `WitnessK94.lean`: Explicit non-negative integer-coordinate point sets and pure-kernel `decide` proofs of `rectilinearCrossing_K74_le_426372`, `rectilinearCrossing_K85_le_752963`, and `rectilinearCrossing_K94_le_1136549`.
- `Questions.lean`: Exports the three improved upper-bound theorems and registers the corresponding open optimality lower-bound questions (`@[open_question, search_keys ...]`).

## Verification

```bash
lake build TruthMines.RectilinearCrossingNumber.Questions
python3 tools/verify_lean.py --compiled TruthMines/RectilinearCrossingNumber/*.lean
```
