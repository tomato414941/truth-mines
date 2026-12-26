/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.InfiniteLattice
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# Result Statement: Stationary Action Gap, `2 π²` Small-Curvature Asymptotic Lower Bound, and Minimal Stationary Attainment for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`

Formalizes the infinite-volume 4D `SU(2)` Wilson lattice gauge defect action
`wilsonDefectActionZ4` on `ℤ⁴` (`SiteZ4 := Fin 4 → ℤ`), its manifold-intrinsic compactly
supported first-variation stationarity predicate `IsStationaryWilsonZ4`, and an unconditional
classical stationary action-gap, `2 π²` small-curvature asymptotic lower-bound, and global
minimal-action attainment theorem (`Claim.smallCurvatureStationaryActionGapSU2`) valid across
all chiralities without topological-charge or self-duality hypotheses.

## Mathematical Scope and Literature Context
- **Discrete Wilson action and pure-gauge structure on `ℤ⁴`**:
  **K. G. Wilson**, *Confinement of quarks*, Phys. Rev. D **10**, 2445–2459 (1974);
  **M. Lüscher**, *Topology of lattice gauge fields*, Commun. Math. Phys. **85**, 39–48 (1982).
- **Continuum 4D classical Yang–Mills small-curvature isolation and one-instanton threshold**:
  **J.-P. Bourguignon and H. B. Lawson**, *Stability and isolation phenomena for Yang–Mills fields*,
  Commun. Math. Phys. **79**, 189–230 (1981); **C. L. Shen**, Math. Z. **180**, 69–77 (1982);
  **K. K. Uhlenbeck**, Commun. Math. Phys. **83**, 11–29 (1982); **P. M. N. Feehan**, *Energy gap
  for Yang–Mills connections, I: Four-dimensional closed Riemannian manifolds*, Adv. Math. **296**,
  55–84 (2016); **M. J. Gursky, C. L. Kelleher, and J. Streets**, *A conformally invariant gap
  theorem in Yang–Mills theory*, Commun. Math. Phys. **361**(3), 1155–1167 (2018)
  (`arXiv:1708.01157`, Theorem 1.1, §3.2, and Corollary 1.3, establishing the continuum one-instanton
  energy threshold `16 π²` in their `-tr(AB)/2` and `|dx¹²|² = 2` convention, corresponding to
  `8 π²` in standard `|F|²/4` physics normalization and `2 π²` in the normalized lattice plaquette
  defect `1 - Re(tr U_p)/2`). Continuum Bochner–Kato, conformal Yamabe, and removable-singularity
  proofs do not transfer directly to discrete `SU(2)` parallel transport on `ℤ⁴`.
- **Discrete center-flip witness, lattice instanton scale dependence, and global attainment**:
  Flipping a single link at the origin to `-I₂ ∈ Z(SU(2))` and setting all other links to `I₂`
  produces a direct non-pure-gauge stationary `SU(2)` configuration on `ℤ⁴` with `plaquetteDefectZ4 = 2`
  on the 6 incident plaquettes and exact Wilson defect action `12` (Clause 1), witnessing
  non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U` and showing that a small-defect
  bound `< 2` is necessary for any stationary action lower bound above `12` (in particular for
  `2 π² ≈ 19.7392`). In the small-defect regime, **M. García Pérez, A. González-Arroyo, J. Snippe,
  and P. van Baal**, *Instantons from over-improved cooling*, Nucl. Phys. B **413**, 535–552 (1994)
  (`arXiv:hep-lat/9309009`, §1 and Eq. (19) at `ε = 1`) show that smooth discretized instantons of
  scale `ρ ≫ a` have standard Wilson action below the continuum one-instanton value by an
  `O((a/ρ)²)` lattice-artefact term (`8 π² {1 - (1/5)(a/ρ)² + …}`), causing standard Wilson cooling
  to shrink smooth instantons into non-stationary lattice dislocations (**D. J. R. Pugh and
  M. Teper**, Phys. Lett. B **224**, 159–165 (1989); **T. DeGrand, A. Hasenfratz, and D. Zhu**,
  Nucl. Phys. B **475**, 321–338 (1996), `arXiv:hep-lat/9603015`). Clause 2 establishes quantitative
  small-curvature vacuum isolation below `12 π² / 11`, and Clause 3 establishes the one-sided
  asymptotic small-curvature lower bound `2 π² - ε ≤ wilsonDefectActionZ4 U` as `δ → 0⁺` (leaving
  open whether non-trivial stationary Wilson fields exist at arbitrarily small `δ` and whether `2 π²`
  is optimal on `ℤ⁴`). Clauses 4–5 eliminate all plaquette-defect and chirality hypotheses to
  establish an unconditional global stationary action gap `(1 / 180000 : ℝ) < wilsonDefectActionZ4 U`
  (where `1 / 180000` is a constructive proof artifact from Clause 2) and global attainment of the
  minimal non-trivial stationary Wilson defect action on `ℤ⁴` (`∈ (1 / 180000, 12]`) via discrete
  concentration-compactness modulo `ℤ⁴` translations, since the `2 π² > 12` small-curvature
  asymptotic barrier prevents diffuse vanishing of any minimizing sequence of action `≤ 12`.
  All results concern deterministic classical critical points of `wilsonDefectActionZ4` rather than
  quantum spectral gaps of finite-`β` Gibbs measures.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryGap

open TruthMines.Core.MeasureTheory.GaugeTheory

/-- Positively oriented elementary plaquettes `(x, μ, ν)` on `ℤ⁴` with `0 ≤ μ < ν < 4`,
matching `TruthMines.Core.MeasureTheory.GaugeTheory.Plaquette4D` in infinite volume. -/
abbrev PlaquetteZ4 : Type :=
  { p : SiteZ4 × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- Oriented plaquette holonomy
`U_p = U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹` on `ℤ⁴`,
matching `TruthMines.Core.MeasureTheory.GaugeTheory.plaquetteHolonomy`. -/
def plaquetteHolonomyZ4 {G : Type*} [Group G] (U : LinkField G) (p : PlaquetteZ4) : G :=
  U (p.1.1, p.1.2.1) * U (shiftSiteZ4 p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSiteZ4 p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

/-- Normalized elementary Wilson plaquette defect `1 - Re(tr U_p) / N ∈ [0, 2]` on `ℤ⁴`,
matching the summand of `TruthMines.Core.MeasureTheory.GaugeTheory.wilsonAction`. -/
noncomputable def plaquetteDefectZ4 {N : ℕ} (U : LinkField (SUN N)) (p : PlaquetteZ4) : ℝ :=
  1 - (plaquetteHolonomyZ4 U p).1.trace.re / (N : ℝ)

/-- Finite total Wilson defect action condition on `ℤ⁴`. -/
def HasFiniteWilsonActionZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  Summable (plaquetteDefectZ4 U)

/-- Infinite-volume unscaled 4D Wilson defect action `S_def(U) = ∑'_{p ∈ P(ℤ⁴)} (1 - Re(tr U_p)/N)`. -/
noncomputable def wilsonDefectActionZ4 {N : ℕ} (U : LinkField (SUN N)) : ℝ :=
  ∑' p : PlaquetteZ4, plaquetteDefectZ4 U p

/-- Global pure-gauge equivalence to the trivial vacuum link configuration `1` on `ℤ⁴`
under `TruthMines.Core.MeasureTheory.GaugeTheory.gaugeTransformZ4`. -/
def IsPureGaugeZ4 {G : Type*} [Group G] (U : LinkField G) : Prop :=
  ∃ g : SiteZ4 → G, U = gaugeTransformZ4 g (fun _ => 1)

/-- Manifold-intrinsic first-variation stationarity for the 4D Wilson defect action on `ℤ⁴`:
`U` has summable plaquette defect and `t ↦ wilsonDefectActionZ4 (γ t)` has zero derivative at
`t = 0` along every finitely-supported `SUN N`-valued curve `γ` through `U` whose matrix entries
are differentiable at `t = 0`. -/
def IsStationaryWilsonZ4 {N : ℕ} (U : LinkField (SUN N)) : Prop :=
  HasFiniteWilsonActionZ4 U ∧
    ∀ γ : ℝ → LinkField (SUN N),
      γ 0 = U →
      (∃ S : Finset LinkZ4, ∀ (t : ℝ) (e : LinkZ4), e ∉ S → γ t e = U e) →
      (∀ (e : LinkZ4) (i j : Fin N), DifferentiableAt ℝ (fun t : ℝ => (γ t e).1 i j) 0) →
      HasDerivAt (fun t : ℝ => wilsonDefectActionZ4 (γ t)) 0 0

/-- **Stationary Action Gap, `2 π²` Small-Curvature Asymptotic Lower Bound, and Minimal Stationary
Attainment for 4D `SU(2)` Lattice Yang–Mills on `ℤ⁴`**:
1. *(Large-defect non-vacuity witness at `S_def = 12`, `δ_max = 2`)*: There exists a
   non-pure-gauge finite-action stationary `SU(2)` link configuration on `ℤ⁴` (the direct
   single-link `ℤ₂` center-flip configuration) with exact Wilson defect action `12`, demonstrating
   non-vacuity of `IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U` and showing that a small-defect
   bound `< 2` is necessary for any stationary action lower bound above `12`.
2. *(Quantitative small-curvature vacuum isolation below `12 π² / 11`)*:
   Every finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` with plaquette defect
   `plaquetteDefectZ4 U p ≤ 1 / 180000` everywhere and `wilsonDefectActionZ4 U ≤ 12 * π^2 / 11`
   is globally pure gauge (`IsPureGaugeZ4 U`).
3. *(All-chirality `2 π²` small-curvature asymptotic lower bound)*:
   For every `ε > 0`, there exists `δ > 0` such that every non-pure-gauge finite-action stationary
   `SU(2)` link configuration `U` on `ℤ⁴` with `plaquetteDefectZ4 U p ≤ δ` everywhere satisfies
   `2 * π^2 - ε ≤ wilsonDefectActionZ4 U`.
4. *(Unconditional global stationary action gap on `ℤ⁴`)*:
   Every non-pure-gauge finite-action stationary `SU(2)` link configuration `U` on `ℤ⁴` (with no
   plaquette-defect or chirality hypothesis) satisfies `(1 / 180000 : ℝ) < wilsonDefectActionZ4 U`.
5. *(Unconditional global attainment of minimal non-trivial stationary action on `ℤ⁴`)*:
   There exists a non-pure-gauge finite-action stationary `SU(2)` link configuration `U_min` on
   `ℤ⁴` attaining the global infimum of `wilsonDefectActionZ4` over all non-pure-gauge stationary
   `SU(2)` configurations, with `(1 / 180000 : ℝ) < wilsonDefectActionZ4 U_min` and
   `wilsonDefectActionZ4 U_min ≤ 12`. -/
def Claim.smallCurvatureStationaryActionGapSU2 : Prop :=
  (∃ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U ∧ ¬ IsPureGaugeZ4 U ∧ wilsonDefectActionZ4 U = 12) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ 1 / 180000) →
      wilsonDefectActionZ4 U ≤ 12 * Real.pi ^ 2 / 11 →
      IsPureGaugeZ4 U) ∧
  (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        (∀ p : PlaquetteZ4, plaquetteDefectZ4 U p ≤ δ) →
        2 * Real.pi ^ 2 - ε ≤ wilsonDefectActionZ4 U) ∧
  (∀ U : LinkField (SUN 2),
      IsStationaryWilsonZ4 U →
      ¬ IsPureGaugeZ4 U →
      (1 / 180000 : ℝ) < wilsonDefectActionZ4 U) ∧
  (∃ U_min : LinkField (SUN 2),
      IsStationaryWilsonZ4 U_min ∧
      ¬ IsPureGaugeZ4 U_min ∧
      (1 / 180000 : ℝ) < wilsonDefectActionZ4 U_min ∧
      wilsonDefectActionZ4 U_min ≤ 12 ∧
      ∀ U : LinkField (SUN 2),
        IsStationaryWilsonZ4 U →
        ¬ IsPureGaugeZ4 U →
        wilsonDefectActionZ4 U_min ≤ wilsonDefectActionZ4 U)

end TruthMines.Results.YangMills4DStationaryGap
