# 4D `SU(2)` Lattice Yang–Mills Stationary Action Gap, `2 π²` Small-Curvature Asymptotic Lower Bound, and Minimal Stationary Attainment on `ℤ⁴`

## Overview

This Result package (`TruthMines.Results.YangMills4DStationaryGap`) proves an unconditional global classical stationary action gap, quantitative small-curvature vacuum isolation, an all-chirality `2 π²` small-curvature asymptotic lower bound, and unconditional global attainment of the minimal non-trivial stationary Wilson defect action for 4D `SU(2)` lattice Yang–Mills theory on the infinite hypercubic lattice `ℤ⁴`, directly connected to `TruthMines.Core.MeasureTheory.GaugeTheory.{InfiniteLattice,SUNHaar}`.

Let `U : LinkField (SUN 2)` be a link field on `ℤ⁴`, let

$$S_{\mathrm{def}}(U) = \sum_{p \in P(\mathbb{Z}^4)} \left(1 - \frac{1}{2}\operatorname{Re}\operatorname{tr}(U_p)\right)$$

be the infinite-volume 4D Wilson defect action (`wilsonDefectActionZ4`), let `IsPureGaugeZ4 U` denote global gauge equivalence to the trivial vacuum configuration `1` under `gaugeTransformZ4`, and let `IsStationaryWilsonZ4 U` denote summable defect action together with vanishing first derivative of `S_def` along every finitely supported differentiable `SU(2)` perturbation curve on `ℤ⁴`.

`Solution.smallCurvatureStationaryActionGapSU2` establishes five linked results (`Claim.smallCurvatureStationaryActionGapSU2`) for deterministic classical stationary configurations on `ℤ⁴`:

1. **Large-defect stationary `ℤ₂` center-flip witness (`S_def = 12`, `δ_max = 2`)**: Flipping a single link at the origin to `-I₂ ∈ Z(SU(2))` and setting all other links to `I₂` (`centerFlipConfig`) gives an explicit non-pure-gauge stationary `SU(2)` link field on `ℤ⁴` with exact Wilson defect action `12`, witnessing non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U` and showing that a small-plaquette-defect bound `< 2` is necessary for any stationary action lower bound above `12`.
2. **Quantitative small-curvature vacuum isolation below `12 π² / 11`**: Every stationary `SU(2)` link field `U` on `ℤ⁴` satisfying `plaquetteDefectZ4 U p ≤ 1 / 180000` everywhere and `wilsonDefectActionZ4 U ≤ 12 * π^2 / 11` is globally pure gauge (`IsPureGaugeZ4 U`).
3. **All-chirality `2 π²` small-curvature asymptotic lower bound**: For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge stationary `SU(2)` link field `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` everywhere satisfies `2 * π^2 - ε ≤ wilsonDefectActionZ4 U`. This establishes a one-sided asymptotic lower bound matching the continuum one-instanton constant `2 π²` (`8 π²` in standard `|F|²/4` physics normalization, or `16 π²` in the `-tr(AB)/2`, `|dx¹²|² = 2` normalization of Gursky–Kelleher–Streets Theorem 1.1 / §3.2 / Corollary 1.3) across all chiralities without topological-charge or self-duality hypotheses. Because smooth discretized instantons under the standard Wilson action have negative `O((a/ρ)²)` lattice-artefact shifts (`8 π² {1 - (1/5)(a/ρ)² + …}`, García Pérez et al. `arXiv:hep-lat/9309009`), optimality of `2 π²` on `ℤ⁴` and existence of non-trivial stationary Wilson fields at arbitrarily small maximum defect `δ` are not claimed and remain open.
4. **Unconditional global stationary action gap on `ℤ⁴`**: Every non-pure-gauge stationary `SU(2)` link field `U` on `ℤ⁴` (with no plaquette-defect or chirality hypothesis) satisfies `(1 / 180000 : ℝ) < wilsonDefectActionZ4 U`. The numerical value `1 / 180000` is a constructive proof artifact obtained by specializing Clause 2 (`S_def ≤ 1 / 180000 ⇒ ∀ p, plaquetteDefectZ4 U p ≤ 1 / 180000`), not a quantitative estimate of the true minimal non-trivial stationary action `≤ 12`.
5. **Unconditional global attainment of minimal non-trivial stationary action on `ℤ⁴`**: There exists a non-pure-gauge stationary `SU(2)` link field `U_min` on `ℤ⁴` attaining the global infimum of `wilsonDefectActionZ4` over all non-pure-gauge stationary `SU(2)` fields on `ℤ⁴`, with `1 / 180000 < wilsonDefectActionZ4 U_min ≤ 12`.

## Proof Architecture

- `Statement.lean`: Public definitions (`PlaquetteZ4`, `plaquetteHolonomyZ4`, `plaquetteDefectZ4`, `HasFiniteWilsonActionZ4`, `wilsonDefectActionZ4`, `IsPureGaugeZ4`, `IsStationaryWilsonZ4`) and `Claim.smallCurvatureStationaryActionGapSU2`.
- `Basic.lean`, `CenterFlipWitness.lean`, `EulerLagrange.lean`, `QuaternionBianchi.lean`: Maximal-tree axial gauge reconstruction (`IsPureGaugeZ4 ↔ ∀ p, plaquetteDefectZ4 U p = 0`), direct single-link `ℤ₂` center-flip stationary saddle (`S_def = 12`, Clause 1), 6-plaquette `SU(2)` lattice Euler–Lagrange equation, and exact quaternion/non-abelian Bianchi cube identities on `ℤ⁴`.
- `WeitzenbockKato.lean`, `FundamentalWeitzenbock.lean`, `OppositeEndKato.lean`, `OppositeEndProductRule.lean`, `OppositeEndBounds.lean`: Self-dual / anti-self-dual `'t Hooft` chiral curvature decomposition on `ℤ⁴`, exact discrete fundamental-representation Weitzenböck identity and factor-`2/3` refined Kato inequality at both endpoints of every plaquette edge, and non-linear discrete Bianchi/Euler–Lagrange cubic error bounds.
- `KnotheTransport1D.lean`, `KnotheTransport4D.lean`, `Sobolev4D.lean`: Elementary Knothe–Brenier 1D and 4D mass-transport proofs of the sharp continuum 4D Aubin–Talenti Euclidean `L²`-Sobolev inequality (`C_AT = 3 / (4 √6 π)`) and 4D `L³` Gagliardo–Nirenberg interpolation on compact hypercubes `[-A, A]⁴`.
- `LaplaceKernel1D.lean`, `LaplaceSmoothingGap.lean`, `VacuumIsolation.lean`, `TwoPiSqFloor.lean`: Discrete-to-continuum bi-exponential Laplace-box smoothing `W_r(x, z)`, 4D discrete Poincaré variance estimate, `r = 4/5` small-curvature `ℓ³` contraction (Clause 2), and the inverse-RMS test function `ψ(x) = ∫ W_r(x, z) / √(U_2(z) + ε^2) dz` cancelling the `1/3` Kato gap against the `1/2` RMS chain-rule factor to establish the `2 π²` asymptotic lower bound as `r → 0` and `δ → 0` (Clause 3).
- `StationaryMinimum.lean`, `Solution.lean`: Unconditional global stationary action gap (Clause 4), converse 6-plaquette Euler–Lagrange stationarity theorem, discrete concentration-compactness modulo `ℤ⁴` translations via the `2 π² > 13 > 12` small-curvature asymptotic barrier and Tychonoff compactness of `(SUN 2)^{LinkZ4}` (Clause 5), and public solution wiring.

## Primary References

- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D **10**, 2445–2459 (1974).
- M. Lüscher, *Topology of lattice gauge fields*, Commun. Math. Phys. **85**, 39–48 (1982).
- J.-P. Bourguignon and H. B. Lawson, *Stability and isolation phenomena for Yang–Mills fields*, Commun. Math. Phys. **79**, 189–230 (1981).
- P. M. N. Feehan, *Energy gap for Yang–Mills connections, I: Four-dimensional closed Riemannian manifolds*, Adv. Math. **296**, 55–84 (2016).
- M. J. Gursky, C. L. Kelleher, and J. Streets, *A conformally invariant gap theorem in Yang–Mills theory*, Commun. Math. Phys. **361**(3), 1155–1167 (2018) (`arXiv:1708.01157`).
- M. García Pérez, A. González-Arroyo, J. Snippe, and P. van Baal, *Instantons from over-improved cooling*, Nucl. Phys. B **413**, 535–552 (1994) (`arXiv:hep-lat/9309009`).
- D. J. R. Pugh and M. Teper, Phys. Lett. B **224**, 159–165 (1989); T. DeGrand, A. Hasenfratz, and D. Zhu, Nucl. Phys. B **475**, 321–338 (1996) (`arXiv:hep-lat/9603015`).
