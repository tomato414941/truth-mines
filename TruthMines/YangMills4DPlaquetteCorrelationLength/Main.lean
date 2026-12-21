module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TileEntropyAndGaussianCoupling

/-!
# Weak-Coupling Axial Plaquette Decay-Rate Vanishing and Extended-Real Correlation-Length Divergence in 4D `SU(N)` Lattice Gauge Theory

Main entry point for `TruthMines.YangMills4DPlaquetteCorrelationLength`.

For four-dimensional compact `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory with normalized action
`S_W(β, U) = β ∑_p (1 - (1 / N) Re Tr U_p)` (`β = 2 β_Ch` for `SU(2)`) and any even-time periodic
infinite-volume weak limit `μ` (`IsEvenTimePeriodicLimit N β μ`, with arbitrary spatial torus side
parities `L_k 1, L_k 2, L_k 3 → ∞`), let `B_x(ω) = β * (1 - (1 / N) Re Tr U_{x, 12}(ω))` and
`C_μ(r) = plaquetteAxialCorrelator β μ r = Cov_μ(B_0, B_{r e_0})` (`r ∈ ℕ`).

Combining infinite-volume Osterwalder–Schrader site and link reflection positivity
(`PeriodicInfiniteVolumeLimit`) with the weak-coupling mesoscopic tile-coupling lower bound
(`TileEntropyAndGaussianCoupling` + `TileMaxwellComparison` + `FreeMaxwellPlaquetteCovariance`) at
separation `r_*(β) = ⌊κ * β ^ (1 / 384) * (log β) ^ (-3 / 32)⌋₊` establishes:

1. **Non-Vacuity Across All-Even and Odd-Spatial Periodic Exhaustions**
   (`exists_evenTimePeriodicLimit`, `exists_oddSpatialPeriodicLimit`):
   Even-time periodic infinite-volume `SU(N)` Wilson limits exist unconditionally for every `N : ℕ`
   and `β ∈ ℝ`, including both all-even hypercubes and `2(k + 2) × (2k + 3)³` mixed-parity boxes.
2. **Quantitative Weak-Coupling Axial Decay-Rate Bound**
   (`plaquetteAxialCorrelator_pos_and_decayRate_le`):
   For every `N ≥ 2`, there exist `β₁ > 1` and `K > 0` such that for all `β ≥ β₁` and every
   `IsEvenTimePeriodicLimit N β μ`:
   - `∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r`,
   - `r ↦ C_μ(r + 1) / C_μ(r)` is monotone non-decreasing with limit `r_edge ∈ (0, 1]`,
   - `lim_{r → ∞} (-log C_μ(r)) / r = -log r_edge`, and
   - `0 ≤ 1 - r_edge ≤ -log r_edge ≤ K * β ^ (-1 / 384) * (log β) ^ (35 / 32)`.
3. **Uniform Weak-Coupling Vanishing of Axial Decay Rate & Divergence of Extended-Real Correlation Length**
   (`plaquetteAxialDecayRate_uniform_tendsto_zero`, `axialCorrelationLengthENN`,
   `plaquetteAxialCorrelationLengthENN_uniform_tendsto_top`):
   As `β → ∞`, the axial exponential decay rate `M_μ = -log r_edge` (and spectral gap `1 - r_edge`)
   converges to `0` uniformly over all even-time periodic infinite-volume limits `μ`, and the
   extended-nonnegative-real axial correlation length
   `axialCorrelationLengthENN r_edge = (ENNReal.ofReal (-log r_edge))⁻¹ : ℝ≥0∞` (with `0⁻¹ = ⊤`)
   diverges uniformly to `⊤ : ℝ≥0∞` (resolving the axial elementary-plaquette weak-coupling subcase
   of Chatterjee, `arXiv:1803.01950`, Problem 5.1(ii) for all `SU(N)`, `N ≥ 2`).
4. **Unnormalized Plaquette Trace Corollary & Exact `SU(2)` Reality**
   (`su2_trace_im_eq_zero`, `plaquetteTraceAxialCorrelator_pos_and_decayRate_le`):
   Every `W ∈ SU(2)` has real trace (`W.1.trace.im = 0`), and for all `N ≥ 2` the unnormalized
   trace correlator `Cov_μ(Re Tr U_{p_0}, Re Tr U_{p_{r e_0}})` is strictly positive at all `r ∈ ℕ`
   with the identical asymptotic axial decay rate
   `-log r_edge ≤ K * β ^ (-1 / 384) * (log β) ^ (35 / 32)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-! ## Section 1: Unconditional Zero-Lag Variance Ceiling and Exact `SU(2)` Trace Reality -/

/-- Every matrix `W ∈ SU(2)` has real trace (`W.1.trace.im = 0`), so for `N = 2` the real-trace
observable `infinitePlaquetteReTrace` coincides identically with the full unnormalized plaquette
trace `Tr U_p`. -/
theorem su2_trace_im_eq_zero (W : SUN 2) : W.1.trace.im = 0 := by
  have hmem := Matrix.mem_specialUnitaryGroup_iff.mp W.2
  have hU : W.1ᴴ * W.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hmem.1
  have hdet : W.1.det = 1 := hmem.2
  rw [Matrix.det_fin_two] at hdet
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![W.1 1 1, -W.1 0 1; -W.1 1 0, W.1 0 0]
  have hWC : W.1 * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, ↓reduceIte, Fin.reduceEq]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hC_eq : C = W.1ᴴ := by
    calc
      C = 1 * C := (Matrix.one_mul C).symm
      _ = (W.1ᴴ * W.1) * C := by rw [hU]
      _ = W.1ᴴ * (W.1 * C) := Matrix.mul_assoc _ _ _
      _ = W.1ᴴ * 1 := by rw [hWC]
      _ = W.1ᴴ := Matrix.mul_one _
  have h11 : W.1 1 1 = star (W.1 0 0) := by
    have h00 := congrFun (congrFun hC_eq 0) 0
    simpa [C, Matrix.conjTranspose_apply] using h00
  have htr : W.1.trace = W.1 0 0 + W.1 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr, h11, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]

/-- **Unconditional Zero-Lag Plaquette Variance Ceiling**:
For every `N ≥ 1`, every `β ∈ ℝ`, and every probability measure `μ` on `InfiniteGaugeConfig N`,
`plaquetteAxialCorrelator β μ 0 ≤ 4 * β ^ 2`. -/
theorem plaquetteAxialCorrelator_zero_le_four_mul_sq {N : ℕ} (hN : 1 ≤ N) (β : ℝ)
    (μ : ProbabilityMeasure (InfiniteGaugeConfig N)) :
    plaquetteAxialCorrelator β μ 0 ≤ 4 * β ^ (2 : ℕ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let ν : Measure (InfiniteGaugeConfig N) := (μ : Measure (InfiniteGaugeConfig N))
  let B₀ : InfiniteGaugeConfig N → ℝ := infinitePlaquetteDefect β (timeAxisSiteZ4 0)
  have hB₀_sq : ∀ ω : InfiniteGaugeConfig N, B₀ ω * B₀ ω ≤ 4 * β ^ (2 : ℕ) := by
    intro ω
    have htr : |((infinitePlaquetteHolonomy ω (timeAxisSiteZ4 0) 1 2).1.trace.re)| ≤ (N : ℝ) :=
      abs_re_trace_le_dim_of_mem_unitaryGroup
        (Matrix.mem_specialUnitaryGroup_iff.mp
          (infinitePlaquetteHolonomy ω (timeAxisSiteZ4 0) 1 2).2).1
    have hdiv : |((infinitePlaquetteHolonomy ω (timeAxisSiteZ4 0) 1 2).1.trace.re) / (N : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hNr, div_le_one hNr]
      exact htr
    have h1 : |1 - ((infinitePlaquetteHolonomy ω (timeAxisSiteZ4 0) 1 2).1.trace.re) / (N : ℝ)| ≤ 2 := by
      have htri := abs_sub (1 : ℝ)
        (((infinitePlaquetteHolonomy ω (timeAxisSiteZ4 0) 1 2).1.trace.re) / (N : ℝ))
      rw [abs_one] at htri
      linarith
    have hB_abs : |B₀ ω| ≤ 2 * |β| := by
      dsimp only [B₀]
      unfold infinitePlaquetteDefect
      rw [abs_mul]
      nlinarith [abs_nonneg β]
    have hsq : (B₀ ω) ^ (2 : ℕ) ≤ (2 * |β|) ^ (2 : ℕ) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hB_abs 2
      rwa [sq_abs] at h
    have h4 : (2 * |β|) ^ (2 : ℕ) = 4 * β ^ (2 : ℕ) := by
      calc
        (2 * |β|) ^ (2 : ℕ) = 4 * |β| ^ (2 : ℕ) := by ring
        _ = 4 * β ^ (2 : ℕ) := by rw [sq_abs]
    nlinarith [show B₀ ω * B₀ ω = (B₀ ω) ^ (2 : ℕ) by ring]
  have hint : Integrable (fun ω => B₀ ω * B₀ ω) ν :=
    ((continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0)).mul
      (continuous_infinitePlaquetteDefect β (timeAxisSiteZ4 0))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : (∫ ω, B₀ ω * B₀ ω ∂ν) ≤ 4 * β ^ (2 : ℕ) := by
    calc
      (∫ ω, B₀ ω * B₀ ω ∂ν) ≤ ∫ _ω, (4 * β ^ (2 : ℕ)) ∂ν :=
        integral_mono hint (integrable_const _) hB₀_sq
      _ = 4 * β ^ (2 : ℕ) := by simp [probReal_univ]
  unfold plaquetteAxialCorrelator
  change (∫ ω, B₀ ω * B₀ ω ∂ν) - (∫ ω, B₀ ω ∂ν) * (∫ ω, B₀ ω ∂ν) ≤ 4 * β ^ (2 : ℕ)
  nlinarith [sq_nonneg (∫ ω, B₀ ω ∂ν)]

/-! ## Section 2: Infinite-Volume Mesoscopic Plaquette Covariance Transfer -/

/-- Transfers the finite-torus weak-coupling mesoscopic plaquette covariance lower bound to every
even-time periodic infinite-volume limit `IsEvenTimePeriodicLimit N β μ`. -/
theorem infiniteVolume_mesoscopic_plaquetteCovariance_lowerBound
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ c_cov C_err : ℝ),
      Real.exp 1 < β₀ ∧ 0 < c_cov ∧ 0 < C_err ∧
      ∀ {β : ℝ}, β₀ ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          ∀ {r : ℕ}, 1 ≤ r → 4 * r ≤ ⌊β ^ ((1 : ℝ) / 24)⌋₊ →
            c_cov / ((r : ℝ) ^ (8 : ℕ)) -
                C_err * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4) ≤
              plaquetteAxialCorrelator β μ r := by
  obtain ⟨β₀, c_cov, C_err, hβ₀, hc_cov, hC_err, htorus⟩ :=
    wilsonPeriodic_mesoscopic_plaquetteCovariance_lowerBound hN
  refine ⟨β₀, c_cov, C_err, hβ₀, hc_cov, hC_err, fun {β} hβ {μ} hμ {r} hr1 hr4 => ?_⟩
  rcases hμ with ⟨L, _M, hpos, _heven, htend, hlim⟩
  let S : ℕ := 8 * ⌊β ^ ((1 : ℝ) / 24)⌋₊ + 8
  have hev_all : ∀ᶠ k in atTop, ∀ ν : Fin 4, S ≤ L k ν := by
    rw [eventually_all]
    exact fun ν => (htend ν).eventually_ge_atTop S
  refine ge_of_tendsto (tendsto_plaquetteAxialCorrelator hlim β r) ?_
  filter_upwards [hev_all] with k hk
  have : ∀ ν, NeZero (L k ν) := hpos k
  exact htorus hβ (L k) hk hr1 hr4

/-! ## Section 3: Main Weak-Coupling Axial Decay-Rate and Extended-Real Correlation-Length Theorems -/

/-- Extended-nonnegative-real axial correlation length `ξ_μ ∈ [0, ∞]` associated to the
monotone-ratio limit `r_edge ∈ (0, 1]` of an axial correlator, defined as the extended-real
reciprocal `(ENNReal.ofReal (-log r_edge))⁻¹ : ℝ≥0∞` of the asymptotic exponential decay rate
`M_μ = -log r_edge`. Under the standard `ℝ≥0∞` convention `(0 : ℝ≥0∞)⁻¹ = ⊤`, a vanishing
exponential decay rate (`r_edge = 1`) corresponds to infinite correlation length
`axialCorrelationLengthENN 1 = ⊤`. -/
noncomputable def axialCorrelationLengthENN (r_edge : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (-Real.log r_edge))⁻¹

@[simp]
theorem axialCorrelationLengthENN_one : axialCorrelationLengthENN 1 = ⊤ := by
  simp [axialCorrelationLengthENN]

/-- **Main Theorem 1 — Quantitative Weak-Coupling Axial Plaquette Decay-Rate Bound**:
For every `N ≥ 2`, there exist `β₁ > 1` and `K > 0` such that for all `β ≥ β₁` and every even-time
periodic infinite-volume limit `μ` (`IsEvenTimePeriodicLimit N β μ`):
1. `plaquetteAxialCorrelator β μ r > 0` for all `r ∈ ℕ`;
2. `plaquetteAxialCorrelator β μ r ^ 2 ≤ C_μ(r - 1) * C_μ(r + 1)` for all `r ≥ 1`;
3. `r ↦ C_μ(r + 1) / C_μ(r)` is monotone non-decreasing and converges to `r_edge ∈ (0, 1]`;
4. `lim_{r → ∞} (-log C_μ(r)) / r = -log r_edge`;
5. `0 ≤ 1 - r_edge ≤ -log r_edge ≤ K * β ^ (-1 / 384) * (log β) ^ (35 / 32)`. -/
theorem plaquetteAxialCorrelator_pos_and_decayRate_le {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₁ K : ℝ),
      1 < β₁ ∧ 0 < K ∧
      ∀ {β : ℝ}, β₁ ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
          (∀ r : ℕ, 1 ≤ r →
            (plaquetteAxialCorrelator β μ r) ^ (2 : ℕ) ≤
              plaquetteAxialCorrelator β μ (r - 1) *
                plaquetteAxialCorrelator β μ (r + 1)) ∧
          Monotone (fun r : ℕ =>
            plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
              atTop (𝓝 r_edge) ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            0 ≤ 1 - r_edge ∧
            1 - r_edge ≤ -Real.log r_edge ∧
            -Real.log r_edge ≤
              K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32) := by
  obtain ⟨β₀, c_cov, C_err, hβ₀_gt, hc_cov, hC_err, hmeso⟩ :=
    infiniteVolume_mesoscopic_plaquetteCovariance_lowerBound hN
  let q_ratio : ℝ := (c_cov / (2 * C_err)) ^ ((1 : ℝ) / 8)
  have hq_ratio_pos : 0 < q_ratio := Real.rpow_pos_of_pos (by positivity) _
  let κ : ℝ := min (1 / 16 : ℝ) (q_ratio / 2)
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_le16 : κ ≤ 1 / 16 := min_le_left _ _
  have hκ_le_q : κ ≤ q_ratio := le_trans (min_le_right _ _) (by linarith)
  have hκ8_le : κ ^ (8 : ℕ) ≤ c_cov / (2 * C_err) := by
    calc
      κ ^ (8 : ℕ) ≤ q_ratio ^ (8 : ℕ) := pow_le_pow_left₀ (le_of_lt hκ_pos) hκ_le_q 8
      _ = ((c_cov / (2 * C_err)) ^ ((1 : ℝ) / 8)) ^ ((8 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
      _ = (c_cov / (2 * C_err)) ^ (((1 : ℝ) / 8) * ((8 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = c_cov / (2 * C_err) := by norm_num
  have hlittle : Tendsto (fun x : ℝ => (Real.log x) ^ ((3 : ℝ) / 32) / x ^ ((1 : ℝ) / 384))
      atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((3 : ℝ) / 32)
      (show (0 : ℝ) < 1 / 384 by norm_num)).tendsto_div_nhds_zero
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hlittle.eventually (Iio_mem_nhds (by positivity : 0 < κ / 2)))
  let β₁ : ℝ := max (max β₀ (Real.exp 2)) B₀
  let A : ℝ := max (Real.exp 1) (8 / c_cov)
  have hA_pos : 0 < A := lt_max_of_lt_left (Real.exp_pos 1)
  have hlogA_ge1 : 1 ≤ Real.log A := by
    have : Real.exp 1 ≤ A := le_max_left _ _
    have h := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h
  let K : ℝ := (2 * (Real.log A + 10)) / κ
  have hK_pos : 0 < K := by positivity
  have hβ₁_gt1 : 1 < β₁ := by
    have hexp2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
    exact lt_of_lt_of_le hexp2 (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨β₁, K, hβ₁_gt1, hK_pos, fun {β} hβ {μ} hμ => ?_⟩
  have hβ_ge_β₀ : β₀ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ_ge_exp2 : Real.exp 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_ge_B₀ : B₀ ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_gt1 : 1 < β := lt_of_lt_of_le hβ₁_gt1 hβ
  have hβ_pos : 0 < β := lt_trans zero_lt_one hβ_gt1
  have hlogβ_ge2 : 2 ≤ Real.log β := by
    have h := Real.log_le_log (Real.exp_pos 2) hβ_ge_exp2
    rwa [Real.log_exp] at h
  have hlogβ_pos : 0 < Real.log β := by linarith
  have hlogβ_ge1 : 1 ≤ Real.log β := by linarith
  let η : ℝ := β ^ ((1 : ℝ) / 384) * (Real.log β) ^ (-(3 : ℝ) / 32)
  have hη_pos : 0 < η := mul_pos (Real.rpow_pos_of_pos hβ_pos _) (Real.rpow_pos_of_pos hlogβ_pos _)
  have hκη_ge2 : 2 ≤ κ * η := by
    have hsmall : (Real.log β) ^ ((3 : ℝ) / 32) / β ^ ((1 : ℝ) / 384) < κ / 2 := hB₀ β hβ_ge_B₀
    have h1 : ((Real.log β) ^ ((3 : ℝ) / 32) / β ^ ((1 : ℝ) / 384)) * η = 1 := by
      dsimp only [η]
      have hb_ne : β ^ ((1 : ℝ) / 384) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hβ_pos _)
      have hl_prod : (Real.log β) ^ ((3 : ℝ) / 32) * (Real.log β) ^ (-(3 : ℝ) / 32) = 1 := by
        rw [← Real.rpow_add hlogβ_pos]
        norm_num
      calc
        ((Real.log β) ^ ((3 : ℝ) / 32) / β ^ ((1 : ℝ) / 384)) *
            (β ^ ((1 : ℝ) / 384) * (Real.log β) ^ (-(3 : ℝ) / 32))
            = ((Real.log β) ^ ((3 : ℝ) / 32) * (Real.log β) ^ (-(3 : ℝ) / 32)) *
              (β ^ ((1 : ℝ) / 384) / β ^ ((1 : ℝ) / 384)) := by ring
        _ = 1 * 1 := by rw [hl_prod, div_self hb_ne]
        _ = 1 := mul_one 1
    have hlt := mul_lt_mul_of_pos_right hsmall hη_pos
    rw [h1] at hlt
    linarith
  let r_star : ℕ := ⌊κ * η⌋₊
  have hr_ge2 : 2 ≤ r_star := Nat.le_floor hκη_ge2
  have hr_ge1 : 1 ≤ r_star := le_trans (by norm_num) hr_ge2
  have hr_pos : (0 : ℝ) < (r_star : ℝ) := Nat.cast_pos.mpr hr_ge1
  have hr_le_κη : (r_star : ℝ) ≤ κ * η := Nat.floor_le (by positivity)
  have hr_ge_half : (κ * η) / 2 ≤ (r_star : ℝ) := by
    have hlt := Nat.lt_floor_add_one (κ * η)
    linarith
  have hlog_neg_le1 : (Real.log β) ^ (-(3 : ℝ) / 32) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hlogβ_ge1 (by norm_num)
  have hη_le_384 : η ≤ β ^ ((1 : ℝ) / 384) := by
    dsimp only [η]
    calc
      β ^ ((1 : ℝ) / 384) * (Real.log β) ^ (-(3 : ℝ) / 32)
          ≤ β ^ ((1 : ℝ) / 384) * 1 :=
            mul_le_mul_of_nonneg_left hlog_neg_le1
              (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
      _ = β ^ ((1 : ℝ) / 384) := mul_one _
  have h384_le_24 : β ^ ((1 : ℝ) / 384) ≤ β ^ ((1 : ℝ) / 24) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hβ_gt1) (by norm_num)
  have h24_le_β : β ^ ((1 : ℝ) / 24) ≤ β := by
    calc
      β ^ ((1 : ℝ) / 24) ≤ β ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt hβ_gt1) (by norm_num)
      _ = β := Real.rpow_one β
  have hr_le_β : (r_star : ℝ) ≤ β := by
    have h1 : (r_star : ℝ) ≤ (1 / 16 : ℝ) * β ^ ((1 : ℝ) / 24) := by
      calc
        (r_star : ℝ) ≤ κ * η := hr_le_κη
        _ ≤ (1 / 16 : ℝ) * β ^ ((1 : ℝ) / 384) :=
            mul_le_mul hκ_le16 hη_le_384 (le_of_lt hη_pos) (by norm_num)
        _ ≤ (1 / 16 : ℝ) * β ^ ((1 : ℝ) / 24) :=
            mul_le_mul_of_nonneg_left h384_le_24 (by norm_num)
    have h24_pos : 0 < β ^ ((1 : ℝ) / 24) := Real.rpow_pos_of_pos hβ_pos _
    linarith
  have h4r_le_n : 4 * r_star ≤ ⌊β ^ ((1 : ℝ) / 24)⌋₊ := by
    apply Nat.le_floor
    push_cast
    have h1 : (r_star : ℝ) ≤ (1 / 16 : ℝ) * β ^ ((1 : ℝ) / 24) := by
      calc
        (r_star : ℝ) ≤ κ * η := hr_le_κη
        _ ≤ (1 / 16 : ℝ) * β ^ ((1 : ℝ) / 384) :=
            mul_le_mul hκ_le16 hη_le_384 (le_of_lt hη_pos) (by norm_num)
        _ ≤ (1 / 16 : ℝ) * β ^ ((1 : ℝ) / 24) :=
            mul_le_mul_of_nonneg_left h384_le_24 (by norm_num)
    have h24_pos : 0 < β ^ ((1 : ℝ) / 24) := Real.rpow_pos_of_pos hβ_pos _
    linarith
  have hr8_le : ((r_star : ℝ) ^ (8 : ℕ)) ≤
      (c_cov / (2 * C_err)) * β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4) := by
    have hpow1 : (β ^ ((1 : ℝ) / 384)) ^ (8 : ℕ) = β ^ ((1 : ℝ) / 48) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ_pos)]
      norm_num
    have hpow2 : ((Real.log β) ^ (-(3 : ℝ) / 32)) ^ (8 : ℕ) = (Real.log β) ^ (-(3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogβ_pos)]
      norm_num
    calc
      ((r_star : ℝ) ^ (8 : ℕ)) ≤ (κ * η) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (le_of_lt hr_pos) hr_le_κη 8
      _ = κ ^ (8 : ℕ) * (β ^ ((1 : ℝ) / 384)) ^ (8 : ℕ) *
            ((Real.log β) ^ (-(3 : ℝ) / 32)) ^ (8 : ℕ) := by
          dsimp only [η]; ring
      _ = κ ^ (8 : ℕ) * (β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4)) := by
          rw [hpow1, hpow2]; ring
      _ ≤ (c_cov / (2 * C_err)) * (β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hκ8_le
            (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
              (le_of_lt (Real.rpow_pos_of_pos hlogβ_pos _)))
      _ = (c_cov / (2 * C_err)) * β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4) := by ring
  have herr_le_half :
      C_err * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4) ≤
        (c_cov / 2) / ((r_star : ℝ) ^ (8 : ℕ)) := by
    have hr8_pos : 0 < (r_star : ℝ) ^ (8 : ℕ) := pow_pos hr_pos 8
    rw [le_div_iff₀ hr8_pos]
    have hb_cancel : β ^ (-(1 : ℝ) / 48) * β ^ ((1 : ℝ) / 48) = 1 := by
      rw [← Real.rpow_add hβ_pos]; norm_num
    have hl_cancel : (Real.log β) ^ ((3 : ℝ) / 4) * (Real.log β) ^ (-(3 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hlogβ_pos]; norm_num
    calc
      (C_err * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4)) * ((r_star : ℝ) ^ (8 : ℕ))
          ≤ (C_err * β ^ (-(1 : ℝ) / 48) * (Real.log β) ^ ((3 : ℝ) / 4)) *
            ((c_cov / (2 * C_err)) * β ^ ((1 : ℝ) / 48) * (Real.log β) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hr8_le
              (mul_nonneg (mul_nonneg (le_of_lt hC_err)
                (le_of_lt (Real.rpow_pos_of_pos hβ_pos _)))
                (le_of_lt (Real.rpow_pos_of_pos hlogβ_pos _)))
      _ = (C_err * (c_cov / (2 * C_err))) *
            (β ^ (-(1 : ℝ) / 48) * β ^ ((1 : ℝ) / 48)) *
            ((Real.log β) ^ ((3 : ℝ) / 4) * (Real.log β) ^ (-(3 : ℝ) / 4)) := by ring
      _ = c_cov / 2 := by
            rw [hb_cancel, hl_cancel]
            field_simp [ne_of_gt hC_err]
  have hCr_ge : (c_cov / 2) / ((r_star : ℝ) ^ (8 : ℕ)) ≤
      plaquetteAxialCorrelator β μ r_star := by
    have hm := hmeso hβ_ge_β₀ hμ hr_ge1 h4r_le_n
    have hsplit : c_cov / ((r_star : ℝ) ^ (8 : ℕ)) =
        2 * ((c_cov / 2) / ((r_star : ℝ) ^ (8 : ℕ))) := by ring
    linarith
  have hCr_pos : 0 < plaquetteAxialCorrelator β μ r_star :=
    lt_of_lt_of_le (by positivity) hCr_ge
  obtain ⟨hpos_all, hmono, r_edge, hedge_pos, hedge_le1, hq_tend, hlog_tend, h1_nn, h1_le, hrate⟩ :=
    plaquetteAxialCorrelator_decayRate_le_of_pos_at (le_of_lt hβ_pos) hμ hr_ge1 hCr_pos
  refine ⟨hpos_all,
    fun r hr => plaquetteAxialCorrelator_unit_logConvex (le_of_lt hβ_pos) hμ hr,
    hmono, r_edge, hedge_pos, hedge_le1, hq_tend, hlog_tend, h1_nn, h1_le, ?_⟩
  have hC0_le : plaquetteAxialCorrelator β μ 0 ≤ 4 * β ^ (2 : ℕ) :=
    plaquetteAxialCorrelator_zero_le_four_mul_sq (le_trans (by norm_num) hN) β μ
  have hratio_le : plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star ≤
      A * β ^ (10 : ℕ) := by
    have hlow_pos : 0 < (c_cov / 2) / ((r_star : ℝ) ^ (8 : ℕ)) := by positivity
    have h8_le_A : 8 / c_cov ≤ A := le_max_right _ _
    have hr8_β8 : (r_star : ℝ) ^ (8 : ℕ) ≤ β ^ (8 : ℕ) :=
      pow_le_pow_left₀ (le_of_lt hr_pos) hr_le_β 8
    calc
      plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star
          ≤ (4 * β ^ (2 : ℕ)) / ((c_cov / 2) / ((r_star : ℝ) ^ (8 : ℕ))) :=
            div_le_div₀ (by positivity) hC0_le hlow_pos hCr_ge
      _ = (8 / c_cov) * (β ^ (2 : ℕ) * (r_star : ℝ) ^ (8 : ℕ)) := by
            field_simp [ne_of_gt hc_cov, ne_of_gt (pow_pos hr_pos 8)]; ring
      _ ≤ A * (β ^ (2 : ℕ) * β ^ (8 : ℕ)) :=
            mul_le_mul h8_le_A
              (mul_le_mul_of_nonneg_left hr8_β8 (by positivity))
              (by positivity) (le_of_lt hA_pos)
      _ = A * β ^ (10 : ℕ) := by ring
  have hlog_num_le :
      Real.log (plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star) ≤
        (Real.log A + 10) * Real.log β := by
    have hquot_pos : 0 < plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star :=
      div_pos (hpos_all 0) hCr_pos
    calc
      Real.log (plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star)
          ≤ Real.log (A * β ^ (10 : ℕ)) := Real.log_le_log hquot_pos hratio_le
      _ = Real.log A + Real.log (β ^ (10 : ℕ)) :=
          Real.log_mul (ne_of_gt hA_pos) (ne_of_gt (pow_pos hβ_pos 10))
      _ = Real.log A + 10 * Real.log β := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log A * Real.log β + 10 * Real.log β := by
          nlinarith [mul_le_mul_of_nonneg_left hlogβ_ge1 (by linarith : 0 ≤ Real.log A)]
      _ = (Real.log A + 10) * Real.log β := by ring
  have hnum_nn : 0 ≤ (Real.log A + 10) * Real.log β := by nlinarith
  have hdiv_le :
      Real.log (plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star) /
        (r_star : ℝ) ≤
      K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32) := by
    calc
      Real.log (plaquetteAxialCorrelator β μ 0 / plaquetteAxialCorrelator β μ r_star) /
          (r_star : ℝ)
          ≤ ((Real.log A + 10) * Real.log β) / ((κ * η) / 2) :=
            div_le_div₀ hnum_nn hlog_num_le (by positivity) hr_ge_half
      _ = K * (β ^ ((1 : ℝ) / 384))⁻¹ *
            ((Real.log β) ^ (1 : ℝ) * ((Real.log β) ^ (-(3 : ℝ) / 32))⁻¹) := by
            dsimp only [K, η]
            rw [Real.rpow_one]
            field_simp [ne_of_gt hκ_pos,
              ne_of_gt (Real.rpow_pos_of_pos hβ_pos _),
              ne_of_gt (Real.rpow_pos_of_pos hlogβ_pos _)]
      _ = K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32) := by
            rw [← Real.rpow_neg (le_of_lt hβ_pos),
              ← Real.rpow_neg (le_of_lt hlogβ_pos),
              ← Real.rpow_add hlogβ_pos]
            norm_num
  exact le_trans hrate hdiv_le

/-- **Main Theorem 2a — Uniform Weak-Coupling Vanishing of Axial Plaquette Exponential Decay Rate**:
For every `N ≥ 2` and every `ε > 0`, there exists `B > 1` such that for all `β ≥ B` and every
even-time periodic infinite-volume limit `μ` (`IsEvenTimePeriodicLimit N β μ`), the axial
exponential decay rate `M_μ = -log r_edge` exists and satisfies `0 ≤ 1 - r_edge ≤ M_μ < ε`. -/
theorem plaquetteAxialDecayRate_uniform_tendsto_zero {N : ℕ} (hN : 2 ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 < B ∧
      ∀ {β : ℝ}, B ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
              atTop (𝓝 r_edge) ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            1 - r_edge < ε ∧
            -Real.log r_edge < ε := by
  obtain ⟨β₁, K, hβ₁, _hK, hmain⟩ := plaquetteAxialCorrelator_pos_and_decayRate_le hN
  have hzero : Tendsto (fun x : ℝ =>
      K * ((Real.log x) ^ ((35 : ℝ) / 32) / x ^ ((1 : ℝ) / 384))) atTop (𝓝 0) := by
    simpa using
      ((isLittleO_log_rpow_rpow_atTop ((35 : ℝ) / 32)
        (show (0 : ℝ) < 1 / 384 by norm_num)).tendsto_div_nhds_zero).const_mul K
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hzero.eventually (Iio_mem_nhds hε))
  refine ⟨max β₁ B₀, lt_of_lt_of_le hβ₁ (le_max_left _ _), fun {β} hβ {μ} hμ => ?_⟩
  have hβ₁_le : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hB₀_le : B₀ ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_pos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβ₁ hβ₁_le)
  obtain ⟨hpos, _hlc, _hmono, r_edge, hedge_pos, hedge_le1, hq, hlog, _h1nn, h1_le, hrate⟩ :=
    hmain hβ₁_le hμ
  have hlt : K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32) < ε := by
    have hb := hB₀ β hB₀_le
    have hrew : K * ((Real.log β) ^ ((35 : ℝ) / 32) / β ^ ((1 : ℝ) / 384)) =
        K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hβ_pos), neg_div]
      ring
    rwa [← hrew]
  exact ⟨hpos, r_edge, hedge_pos, hedge_le1, hq, hlog,
    lt_of_le_of_lt (le_trans h1_le hrate) hlt,
    lt_of_le_of_lt hrate hlt⟩

/-- **Main Theorem 2b — Uniform Weak-Coupling Divergence of Extended-Real Axial Plaquette
Correlation Length**:
For every `N ≥ 2` and every finite threshold `M : ℝ≥0`, there exists `B > 1` such that for all
`β ≥ B` and every even-time periodic infinite-volume limit `μ` (`IsEvenTimePeriodicLimit N β μ`),
the axial ratio limit `r_edge ∈ (0, 1]` satisfies `(M : ℝ≥0∞) < axialCorrelationLengthENN r_edge`
(covering `r_edge = 1` via `axialCorrelationLengthENN 1 = ⊤`). -/
theorem plaquetteAxialCorrelationLengthENN_uniform_tendsto_top {N : ℕ} (hN : 2 ≤ N)
    (M : ℝ≥0) :
    ∃ B : ℝ, 1 < B ∧
      ∀ {β : ℝ}, B ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteAxialCorrelator β μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              plaquetteAxialCorrelator β μ (r + 1) / plaquetteAxialCorrelator β μ r)
              atTop (𝓝 r_edge) ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            (M : ℝ≥0∞) < axialCorrelationLengthENN r_edge := by
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  obtain ⟨B, hB1, hdecay⟩ :=
    plaquetteAxialDecayRate_uniform_tendsto_zero hN (one_div_pos.mpr hM1_pos)
  refine ⟨B, hB1, fun {β} hβ {μ} hμ => ?_⟩
  obtain ⟨hpos, r_edge, hedge_pos, hedge_le1, hq, hlog, _hgap, hrate_lt⟩ := hdecay hβ hμ
  refine ⟨hpos, r_edge, hedge_pos, hedge_le1, hq, hlog, ?_⟩
  have h_nn : 0 ≤ -Real.log r_edge :=
    neg_nonneg.mpr (Real.log_nonpos (le_of_lt hedge_pos) hedge_le1)
  rcases eq_or_lt_of_le h_nn with h0 | hm_pos
  · unfold axialCorrelationLengthENN
    rw [← h0, ENNReal.ofReal_zero, ENNReal.inv_zero]
    exact ENNReal.coe_lt_top
  · unfold axialCorrelationLengthENN
    have hM1_lt : (M : ℝ) + 1 < (-Real.log r_edge)⁻¹ :=
      (lt_inv_comm₀ hM1_pos hm_pos).mpr (by simpa only [one_div] using hrate_lt)
    have hM_lt : (M : ℝ) < (-Real.log r_edge)⁻¹ := by linarith only [hM1_lt]
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos hm_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hm_pos)).mpr hM_lt

/-- **Main Theorem 3 — Unnormalized Real Plaquette Trace Axial Correlator Corollary**:
For every `N ≥ 2`, `β ≥ β₁`, and `IsEvenTimePeriodicLimit N β μ`, the unnormalized real plaquette
trace connected correlation `plaquetteTraceAxialCorrelator μ r = Cov_μ(Re Tr U_{p_0}, Re Tr U_{p_{r e_0}})`
(which for `SU(2)` is `Cov_μ(Tr U_{p_0}, Tr U_{p_{r e_0}})` by `su2_trace_im_eq_zero`) is strictly
positive at all `r ∈ ℕ` and has the identical asymptotic axial exponential decay rate
`-log r_edge ≤ K * β ^ (-1 / 384) * (log β) ^ (35 / 32)`. -/
theorem plaquetteTraceAxialCorrelator_pos_and_decayRate_le {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₁ K : ℝ),
      1 < β₁ ∧ 0 < K ∧
      ∀ {β : ℝ}, β₁ ≤ β →
        ∀ {μ : ProbabilityMeasure (InfiniteGaugeConfig N)},
          IsEvenTimePeriodicLimit N β μ →
          (∀ r : ℕ, 0 < plaquetteTraceAxialCorrelator μ r) ∧
          ∃ r_edge : ℝ,
            0 < r_edge ∧ r_edge ≤ 1 ∧
            Tendsto (fun r : ℕ =>
              -Real.log (plaquetteTraceAxialCorrelator μ r) / (r : ℝ))
              atTop (𝓝 (-Real.log r_edge)) ∧
            0 ≤ 1 - r_edge ∧
            1 - r_edge ≤ -Real.log r_edge ∧
            -Real.log r_edge ≤
              K * β ^ (-(1 : ℝ) / 384) * (Real.log β) ^ ((35 : ℝ) / 32) := by
  obtain ⟨β₁, K, hβ₁, hK, hmain⟩ := plaquetteAxialCorrelator_pos_and_decayRate_le hN
  refine ⟨β₁, K, hβ₁, hK, fun {β} hβ {μ} hμ => ?_⟩
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  let c : ℝ := (β / (N : ℝ)) ^ (2 : ℕ)
  have hc_pos : 0 < c := by
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hβ_pos : 0 < β := lt_trans zero_lt_one (lt_of_lt_of_le hβ₁ hβ)
    positivity
  obtain ⟨hpos, _hlc, _hmono, r_edge, hedge_pos, hedge_le1, _hq, hlog, h1nn, h1le, hrate⟩ :=
    hmain hβ hμ
  have htr_pos : ∀ r : ℕ, 0 < plaquetteTraceAxialCorrelator μ r := by
    intro r
    have hrel := plaquetteAxialCorrelator_eq_sq_mul_traceCorrelator hN1 β μ r
    have hp := hpos r
    rw [hrel] at hp
    exact (mul_pos_iff_of_pos_left hc_pos).mp hp
  have htr_log : Tendsto (fun r : ℕ =>
      -Real.log (plaquetteTraceAxialCorrelator μ r) / (r : ℝ))
      atTop (𝓝 (-Real.log r_edge)) := by
    have hshift_zero : Tendsto (fun r : ℕ => Real.log c * ((r : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log c)
    have hsum := hlog.add hshift_zero
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr1
    have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hr1)
    have hrel := plaquetteAxialCorrelator_eq_sq_mul_traceCorrelator hN1 β μ r
    change -Real.log (plaquetteAxialCorrelator β μ r) / (r : ℝ) +
        Real.log c * ((r : ℝ))⁻¹ =
      -Real.log (plaquetteTraceAxialCorrelator μ r) / (r : ℝ)
    rw [hrel, show (β / (N : ℝ)) ^ (2 : ℕ) = c from rfl,
      Real.log_mul (ne_of_gt hc_pos) (ne_of_gt (htr_pos r))]
    field_simp [hr_ne]
    ring
  exact ⟨htr_pos, r_edge, hedge_pos, hedge_le1, htr_log, h1nn, h1le, hrate⟩

end TruthMines.YangMills4DPlaquetteCorrelationLength
