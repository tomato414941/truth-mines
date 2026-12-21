module

public import TruthMines.FunctorialityProbeInjectivity.Defs
public import TruthMines.FunctorialityProbeInjectivity.PolynomialLog
public import TruthMines.FunctorialityProbeInjectivity.CrossFieldRealization
import TruthMines.Core.NumberTheory.Transcendence.Shared.Liouville
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Vertical-Line Schwarz Reflection, Shifted-Pole Clearing, and Single-Probe Satake Injectivity

Proves:
1. `symmetric_test_contragredient_obstruction_proof` (**Theorem 1b**).
2. `single_probe_oriented_satake_injectivity_proof` (**Headline Theorem 1**, resolving
   `[Ye26b, §8.3, p. 29]` & `[Ye26a, §12.2, p. 37]`, with full shifted-pole generality on
   `Re(s) = 1 \ {1}` per `[Ye26b, Remark 5.3]`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.FunctorialityProbeInjectivity

open Polynomial BigOperators NumberField Filter Set Asymptotics Bornology
open scoped Topology Classical
open TruthMines.Core.NumberTheory.Arith

/-! ## 1. Complex differentiation and iterated derivatives of conjugated reflections -/

lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hmap : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℂ => starRingEnd ℂ t) := Complex.conjCLE.continuous
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto (0 : ℂ))
    · refine eventually_nhdsWithin_of_forall fun t ht => ?_
      exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr ht
  have hcomp := (Complex.conjCLE.continuous.tendsto f').comp (hf.comp hmap)
  refine hcomp.congr fun t => ?_
  dsimp
  change starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ * (f (starRingEnd ℂ z + starRingEnd ℂ t) -
      f (starRingEnd ℂ z))) =
    t⁻¹ * (starRingEnd ℂ (f (starRingEnd ℂ (z + t))) - starRingEnd ℂ (f (starRingEnd ℂ z)))
  rw [map_mul, map_inv₀, Complex.conj_conj, map_sub, map_add]

lemma conj_mem_ball_one {w : ℂ} {r : ℝ} (hw : w ∈ Metric.ball (1 : ℂ) r) :
    starRingEnd ℂ w ∈ Metric.ball (1 : ℂ) r := by
  rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
  have h1 : starRingEnd ℂ w - 1 = starRingEnd ℂ (w - 1) := by simp
  rw [h1, RingHomIsometric.norm_map]
  exact hw

lemma exists_ball_differentiableOn_of_analyticAt_one {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ f (Metric.ball (1 : ℂ) r) := by
  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (AnalyticAt.eventually_analyticAt hf)
  exact ⟨r, hr, fun z hz => (hball z hz).differentiableAt.differentiableWithinAt⟩

lemma differentiableOn_iteratedDeriv_ball {r : ℝ} :
    ∀ (m : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (1 : ℂ) r) →
      DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (1 : ℂ) r)
  | 0, f, hf => by simpa using hf
  | m + 1, f, hf => by
    have ih := differentiableOn_iteratedDeriv_ball m hf
    have hana : AnalyticOnNhd ℂ (iteratedDeriv m f) (Metric.ball (1 : ℂ) r) :=
      ih.analyticOnNhd Metric.isOpen_ball
    rw [iteratedDeriv_succ]
    intro z hz
    exact (AnalyticAt.deriv (hana z hz)).differentiableAt.differentiableWithinAt

lemma analyticAt_conj_comp_conj_one {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) :
    AnalyticAt ℂ (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) 1 := by
  obtain ⟨r, hr, hdiff⟩ := exists_ball_differentiableOn_of_analyticAt_one hf
  have hdiffOn : DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w)))
      (Metric.ball (1 : ℂ) r) := by
    intro w hw
    have hdf : DifferentiableAt ℂ f (starRingEnd ℂ w) :=
      hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (conj_mem_ball_one hw))
    exact (hasDerivAt_conj_comp_conj hdf.hasDerivAt).differentiableAt.differentiableWithinAt
  exact (hdiffOn.analyticOnNhd Metric.isOpen_ball) 1 (Metric.mem_ball_self hr)

lemma iteratedDeriv_conj_comp_conj_ball {r : ℝ} :
    ∀ (m : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (1 : ℂ) r) →
      ∀ z ∈ Metric.ball (1 : ℂ) r,
        iteratedDeriv m (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) z =
          starRingEnd ℂ (iteratedDeriv m f (starRingEnd ℂ z))
  | 0, f, _, z, _ => rfl
  | m + 1, f, hf, z, hz => by
    have hdiff_m := differentiableOn_iteratedDeriv_ball m hf
    have hev : iteratedDeriv m (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) =ᶠ[𝓝 z]
        (fun w : ℂ => starRingEnd ℂ (iteratedDeriv m f (starRingEnd ℂ w))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact iteratedDeriv_conj_comp_conj_ball m hf w hw
    rw [iteratedDeriv_succ, hev.deriv.eq_of_nhds]
    have hdf : DifferentiableAt ℂ (iteratedDeriv m f) (starRingEnd ℂ z) :=
      hdiff_m.differentiableAt (Metric.isOpen_ball.mem_nhds (conj_mem_ball_one hz))
    rw [(hasDerivAt_conj_comp_conj hdf.hasDerivAt).deriv, iteratedDeriv_succ]

/-- Vertical-line reflection map `s ↦ 2 - conj s` across `Re(s) = 1`. -/
def reflectOne (s : ℂ) : ℂ := 2 - starRingEnd ℂ s

@[simp] lemma reflectOne_involutive (s : ℂ) : reflectOne (reflectOne s) = s := by
  unfold reflectOne
  rw [map_sub, map_ofNat, Complex.conj_conj]
  ring

@[simp] lemma reflectOne_one : reflectOne 1 = 1 := by
  unfold reflectOne
  norm_num

@[simp] lemma reflectOne_re (s : ℂ) : (reflectOne s).re = 2 - s.re := by
  unfold reflectOne
  simp

lemma reflectOne_vertical (y : ℝ) :
    reflectOne (1 + Complex.I * (y : ℂ)) = 1 + Complex.I * (y : ℂ) := by
  unfold reflectOne
  rw [map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma norm_reflectOne_sub_vertical (s : ℂ) (y : ℝ) :
    ‖reflectOne s - (1 + Complex.I * (y : ℂ))‖ = ‖s - (1 + Complex.I * (y : ℂ))‖ := by
  have heq : reflectOne s - (1 + Complex.I * (y : ℂ)) =
      -(starRingEnd ℂ (s - (1 + Complex.I * (y : ℂ)))) := by
    unfold reflectOne
    rw [map_sub, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [heq, norm_neg, RingHomIsometric.norm_map]

lemma reflectOne_mem_ball_vertical {s : ℂ} {y r : ℝ}
    (hs : s ∈ Metric.ball (1 + Complex.I * (y : ℂ)) r) :
    reflectOne s ∈ Metric.ball (1 + Complex.I * (y : ℂ)) r := by
  rw [Metric.mem_ball, dist_eq_norm] at hs ⊢
  rwa [norm_reflectOne_sub_vertical]

lemma reflectOne_mem_ball_one {s : ℂ} {r : ℝ} (hs : s ∈ Metric.ball (1 : ℂ) r) :
    reflectOne s ∈ Metric.ball (1 : ℂ) r := by
  simpa using reflectOne_mem_ball_vertical (y := 0) (by simpa using hs)

lemma hasDerivAt_const_mul_conj_reflectOne (c : ℂ) {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (reflectOne z)) :
    HasDerivAt (fun w : ℂ => c * starRingEnd ℂ (f (reflectOne w))) (-c * starRingEnd ℂ f') z := by
  have h1 : HasDerivAt (fun w : ℂ => -starRingEnd ℂ (f (reflectOne w))) (starRingEnd ℂ f') z := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
    have hmap : Tendsto (fun t : ℂ => -starRingEnd ℂ t) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun t : ℂ => -starRingEnd ℂ t) := Complex.conjCLE.continuous.neg
        exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto (0 : ℂ))
      · refine eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.mpr ?_
        exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr ht
    have hcomp := (Complex.conjCLE.continuous.tendsto f').comp (hf.comp hmap)
    refine hcomp.congr fun t => ?_
    dsimp
    have hrefl : reflectOne z + (-starRingEnd ℂ t) = reflectOne (z + t) := by
      unfold reflectOne
      rw [map_add]
      ring
    change starRingEnd ℂ ((-starRingEnd ℂ t)⁻¹ * (f (reflectOne z + (-starRingEnd ℂ t)) -
        f (reflectOne z))) =
      t⁻¹ * (-starRingEnd ℂ (f (reflectOne (z + t))) - (-starRingEnd ℂ (f (reflectOne z))))
    rw [hrefl, map_mul, inv_neg, map_neg, map_inv₀, Complex.conj_conj, map_sub]
    ring
  simpa [mul_neg, neg_mul] using h1.const_mul (-c)

lemma differentiableOn_neg_conj_reflectOne {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) :
    DifferentiableOn ℂ (fun w : ℂ => -starRingEnd ℂ (f (reflectOne w))) (reflectOne ⁻¹' U) := by
  intro w hw
  have hdf : DifferentiableAt ℂ f (reflectOne w) := hf.differentiableAt (hU.mem_nhds hw)
  have hd := hasDerivAt_const_mul_conj_reflectOne (-1 : ℂ) hdf.hasDerivAt
  simpa using hd.differentiableAt.differentiableWithinAt

lemma iteratedDeriv_const_mul_conj_reflectOne_ball {r : ℝ} :
    ∀ (m : ℕ) (c : ℂ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (Metric.ball (1 : ℂ) r) →
      ∀ z ∈ Metric.ball (1 : ℂ) r,
        iteratedDeriv m (fun w : ℂ => c * starRingEnd ℂ (f (reflectOne w))) z =
          c * (-1 : ℂ) ^ m * starRingEnd ℂ (iteratedDeriv m f (reflectOne z))
  | 0, c, f, _, z, _ => by simp
  | m + 1, c, f, hf, z, hz => by
    have hdiff_m := differentiableOn_iteratedDeriv_ball m hf
    have hev : iteratedDeriv m (fun w : ℂ => c * starRingEnd ℂ (f (reflectOne w))) =ᶠ[𝓝 z]
        (fun w : ℂ => (c * (-1 : ℂ) ^ m) * starRingEnd ℂ (iteratedDeriv m f (reflectOne w))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact iteratedDeriv_const_mul_conj_reflectOne_ball m c hf w hw
    rw [iteratedDeriv_succ, hev.deriv.eq_of_nhds]
    have hdf : DifferentiableAt ℂ (iteratedDeriv m f) (reflectOne z) :=
      hdiff_m.differentiableAt (Metric.isOpen_ball.mem_nhds (reflectOne_mem_ball_one hz))
    rw [(hasDerivAt_const_mul_conj_reflectOne (c * (-1 : ℂ) ^ m) hdf.hasDerivAt).deriv,
      iteratedDeriv_succ, pow_succ]
    ring

/-! ## 2. Proof of Theorem 1b (`symmetric_test_contragredient_obstruction`) -/

theorem symmetric_test_contragredient_obstruction_proof
    (A₁ A₂ : PairCorrelationKernel)
    (h_omitted : A₁.omitted = A₂.omitted)
    (h_probe_real : ∀ p : ℕ, starRingEnd ℂ (A₁.probeChar p) = A₁.probeChar p)
    (h_probe_eq : A₁.probeChar = A₂.probeChar)
    (h_contragredient : ∀ p k : ℕ, A₂.groupedCoeff p k = starRingEnd ℂ (A₁.groupedCoeff p k))
    (h_res : A₂.overlapResidue = starRingEnd ℂ A₁.overlapResidue) :
    (∀ j : ℕ, A₂.secondaryConst j = starRingEnd ℂ (A₁.secondaryConst j)) ∧
    (∀ k : ℕ, (A₁.secondaryConst (2 * k)).re = (A₂.secondaryConst (2 * k)).re) ∧
    (∀ (δ : ℝ) (fHat : ℝ → ℂ) (J : ℕ), IsAdmissibleRealTest δ fHat →
      yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat fHat J =
        yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat fHat J) := by
  let G : ℂ → ℂ := fun z => starRingEnd ℂ (A₁.regKernel (starRingEnd ℂ z))
  have hG_ana : AnalyticAt ℂ G 1 := analyticAt_conj_comp_conj_one A₁.analyticAt_reg_one
  have hray : ∀ σ : ℝ, 1 < σ → A₂.regKernel (σ : ℂ) = G (σ : ℂ) := by
    intro σ hσ
    have hs_re : 1 < (σ : ℂ).re := by simpa using hσ
    have hs₁ := Complex.conjCLE.toContinuousLinearMap.hasSum (A₁.dirichlet_eq (σ : ℂ) hs_re)
    have hs₂ := A₂.dirichlet_eq (σ : ℂ) hs_re
    have hterms : ∀ pk : ℕ × ℕ,
        (if Nat.Prime pk.1 ∧ pk.1 ∉ A₂.omitted ∧ 1 ≤ pk.2 then
            ((Real.log pk.1 : ℂ) ^ 2) * A₂.groupedCoeff pk.1 pk.2 *
              (starRingEnd ℂ (A₂.probeChar pk.1)) ^ pk.2 *
              ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * (σ : ℂ)))
          else 0) =
        (Complex.conjCLE : ℂ → ℂ)
          (if Nat.Prime pk.1 ∧ pk.1 ∉ A₁.omitted ∧ 1 ≤ pk.2 then
            ((Real.log pk.1 : ℂ) ^ 2) * A₁.groupedCoeff pk.1 pk.2 *
              (starRingEnd ℂ (A₁.probeChar pk.1)) ^ pk.2 *
              ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * (σ : ℂ)))
          else 0) := by
      intro pk
      rw [← h_omitted, ← h_probe_eq]
      by_cases hc : Nat.Prime pk.1 ∧ pk.1 ∉ A₁.omitted ∧ 1 ≤ pk.2
      · rw [ite_eq_left hc, ite_eq_left hc, h_contragredient pk.1 pk.2]
        change _ = starRingEnd ℂ _
        have hp_pos : 0 < pk.1 := hc.1.pos
        rw [cpow_neg_nat_mul_ofReal hp_pos σ]
        simp only [map_mul, map_pow, Complex.conj_ofReal, h_probe_real pk.1]
      · rw [ite_eq_right hc, ite_eq_right hc]
        exact (map_zero _).symm
    have hs₁' := hs₁.congr_fun hterms
    have hsum_eq : A₂.regKernel (σ : ℂ) + A₂.overlapResidue / ((σ : ℂ) - 1) ^ 2 =
        starRingEnd ℂ (A₁.regKernel (σ : ℂ) + A₁.overlapResidue / ((σ : ℂ) - 1) ^ 2) :=
      hs₂.unique hs₁'
    rw [map_add, map_div₀, ← h_res, map_pow, map_sub, Complex.conj_ofReal, map_one] at hsum_eq
    have hG_real : G (σ : ℂ) = starRingEnd ℂ (A₁.regKernel (σ : ℂ)) := by
      dsimp [G]
      rw [Complex.conj_ofReal]
    rw [← hG_real] at hsum_eq
    exact add_right_cancel hsum_eq
  have hnot_ev_ne : ¬(∀ᶠ z in 𝓝[≠] (1 : ℂ), A₂.regKernel z ≠ G z) := by
    intro hne
    rw [Filter.Eventually, mem_nhdsWithin] at hne
    obtain ⟨U, hU_open, h1U, hUV⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open 1 h1U
    let σ : ℝ := 1 + r / 2
    have hσ_gt : 1 < σ := by dsimp [σ]; linarith
    have hσ_mem : (σ : ℂ) ∈ U ∩ {(1 : ℂ)}ᶜ := by
      refine ⟨hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : (σ : ℂ) - 1 = ((r / 2 : ℝ) : ℂ) := by dsimp [σ]; push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      · simp only [mem_compl_iff, mem_singleton_iff]
        exact_mod_cast hσ_gt.ne'
    exact hUV hσ_mem (hray σ hσ_gt)
  have hev : A₂.regKernel =ᶠ[𝓝 (1 : ℂ)] G :=
    (AnalyticAt.eventually_eq_or_eventually_ne A₂.analyticAt_reg_one hG_ana).resolve_right
      hnot_ev_ne
  have hconj_all : ∀ j : ℕ, A₂.secondaryConst j = starRingEnd ℂ (A₁.secondaryConst j) := by
    intro j
    obtain ⟨r, hr, hdiff₁⟩ := exists_ball_differentiableOn_of_analyticAt_one A₁.analyticAt_reg_one
    have hderiv_eq : iteratedDeriv j A₂.regKernel 1 =
        starRingEnd ℂ (iteratedDeriv j A₁.regKernel 1) := by
      rw [(hev.iteratedDeriv j).eq_of_nhds]
      simpa [G] using iteratedDeriv_conj_comp_conj_ball j hdiff₁ 1 (Metric.mem_ball_self hr)
    unfold PairCorrelationKernel.secondaryConst
    rw [hderiv_eq, map_div₀, map_natCast]
  have heven_re : ∀ k : ℕ, (A₁.secondaryConst (2 * k)).re = (A₂.secondaryConst (2 * k)).re := by
    intro k
    rw [hconj_all (2 * k), Complex.conj_re]
  refine ⟨hconj_all, heven_re, fun δ fHat J hf => ?_⟩
  exact yeSecondaryFunctional_symmetric_eq_of_even_re_eq hf heven_re J

/-! ## 3. Boundary pole-clearing polynomial and entire Schwarz reflection gluing -/

lemma boundaryClearPoly_reflectOne (P : Finset ℝ) (m : ℕ) (s : ℂ) :
    starRingEnd ℂ (boundaryClearPoly P m (reflectOne s)) = boundaryClearPoly P m s := by
  unfold boundaryClearPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_pow]
  have hterm : starRingEnd ℂ (reflectOne s - (1 + Complex.I * (t : ℂ))) =
      -(s - (1 + Complex.I * (t : ℂ))) := by
    unfold reflectOne
    rw [map_sub, map_sub, map_ofNat, Complex.conj_conj, map_add, map_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hterm, pow_mul, neg_sq, ← pow_mul]

lemma differentiable_boundaryClearPoly (P : Finset ℝ) (m : ℕ) :
    Differentiable ℂ (boundaryClearPoly P m) := by
  unfold boundaryClearPoly
  fun_prop

lemma boundaryClearPoly_ne_zero_of_re_ne_one (P : Finset ℝ) (m : ℕ) {s : ℂ} (hs : s.re ≠ 1) :
    boundaryClearPoly P m s ≠ 0 := by
  unfold boundaryClearPoly
  rw [Finset.prod_ne_zero_iff]
  intro t _
  refine pow_ne_zero (2 * m) (sub_ne_zero.mpr fun heq => hs ?_)
  rw [heq]
  simp

lemma boundaryClearPoly_one_ne_zero {P : Finset ℝ} (h0 : (0 : ℝ) ∉ P) (m : ℕ) :
    boundaryClearPoly P m 1 ≠ 0 := by
  unfold boundaryClearPoly
  rw [Finset.prod_ne_zero_iff]
  intro t ht
  refine pow_ne_zero (2 * m) (sub_ne_zero.mpr fun heq => ?_)
  have him := congrArg Complex.im heq
  simp at him
  exact h0 (him ▸ ht)

lemma boundaryClearPoly_eventually_ne_zero_at_one {P : Finset ℝ} (h0 : (0 : ℝ) ∉ P) :
    ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), ∀ t ∈ P, s ≠ 1 + Complex.I * (t : ℂ) := by
  have hcont : Continuous (boundaryClearPoly P 1) :=
    (differentiable_boundaryClearPoly P 1).continuous
  have hne : boundaryClearPoly P 1 1 ≠ 0 := boundaryClearPoly_one_ne_zero h0 1
  filter_upwards [hcont.continuousAt.eventually_ne hne] with s hs t ht heq
  apply hs
  unfold boundaryClearPoly
  exact Finset.prod_eq_zero ht (by simp [heq])

lemma boundaryClearPoly_poly_bound (P : Finset ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      ‖boundaryClearPoly P m s‖ ≤ C * (1 + ‖s‖) ^ (2 * m * P.card) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, fun s => ?_⟩
    simp [boundaryClearPoly]
  | insert a t hat ih =>
    obtain ⟨Ct, hCt_pos, hCt⟩ := ih
    let Ca : ℝ := (1 + ‖(1 : ℂ) + Complex.I * (a : ℂ)‖) ^ (2 * m)
    have hCa_pos : 0 < Ca := pow_pos (by positivity) (2 * m)
    refine ⟨Ca * Ct, mul_pos hCa_pos hCt_pos, fun s => ?_⟩
    unfold boundaryClearPoly
    rw [Finset.prod_insert hat, norm_mul, norm_pow, Finset.card_insert_of_notMem hat]
    have hsa : ‖s - (1 + Complex.I * (a : ℂ))‖ ≤
        (1 + ‖(1 : ℂ) + Complex.I * (a : ℂ)‖) * (1 + ‖s‖) := by
      have h1 : ‖s - (1 + Complex.I * (a : ℂ))‖ ≤
          ‖s‖ + ‖(1 : ℂ) + Complex.I * (a : ℂ)‖ := norm_sub_le _ _
      have h2 : 0 ≤ ‖s‖ := norm_nonneg s
      have h3 : 0 ≤ ‖(1 : ℂ) + Complex.I * (a : ℂ)‖ := norm_nonneg _
      nlinarith
    have hsa_pow : ‖s - (1 + Complex.I * (a : ℂ))‖ ^ (2 * m) ≤ Ca * (1 + ‖s‖) ^ (2 * m) := by
      calc
        ‖s - (1 + Complex.I * (a : ℂ))‖ ^ (2 * m)
            ≤ ((1 + ‖(1 : ℂ) + Complex.I * (a : ℂ)‖) * (1 + ‖s‖)) ^ (2 * m) :=
              pow_le_pow_left₀ (norm_nonneg _) hsa (2 * m)
        _ = Ca * (1 + ‖s‖) ^ (2 * m) := by rw [mul_pow]
    have ht_le := hCt s
    change ‖s - (1 + Complex.I * (a : ℂ))‖ ^ (2 * m) * ‖boundaryClearPoly t m s‖ ≤ _
    calc
      ‖s - (1 + Complex.I * (a : ℂ))‖ ^ (2 * m) * ‖boundaryClearPoly t m s‖
          ≤ (Ca * (1 + ‖s‖) ^ (2 * m)) * (Ct * (1 + ‖s‖) ^ (2 * m * t.card)) :=
            mul_le_mul hsa_pow ht_le (norm_nonneg _) (by positivity)
      _ = (Ca * Ct) * ((1 + ‖s‖) ^ (2 * m) * (1 + ‖s‖) ^ (2 * m * t.card)) := by ring
      _ = (Ca * Ct) * (1 + ‖s‖) ^ (2 * m * (t.card + 1)) := by
            rw [← pow_add]
            congr 2
            ring

lemma eventuallyEq_neg_conj_reflectOne_of_deriv_re_im
    {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 1)
    (heven : ∀ k : ℕ, (iteratedDeriv (2 * k) F 1).re = 0)
    (hodd : ∀ k : ℕ, (iteratedDeriv (2 * k + 1) F 1).im = 0) :
    F =ᶠ[𝓝 (1 : ℂ)] (fun s => -starRingEnd ℂ (F (reflectOne s))) := by
  let F_refl : ℂ → ℂ := fun s => -starRingEnd ℂ (F (reflectOne s))
  obtain ⟨r, hr, hdiffOn⟩ := exists_ball_differentiableOn_of_analyticAt_one hF
  have hrefl_diffOn : DifferentiableOn ℂ F_refl (Metric.ball (1 : ℂ) r) := by
    have hpre : Metric.ball (1 : ℂ) r ⊆ reflectOne ⁻¹' Metric.ball (1 : ℂ) r :=
      fun z hz => reflectOne_mem_ball_one hz
    exact (differentiableOn_neg_conj_reflectOne hdiffOn Metric.isOpen_ball).mono hpre
  have hF_refl_ana : AnalyticAt ℂ F_refl 1 :=
    (hrefl_diffOn.analyticOnNhd Metric.isOpen_ball) 1 (Metric.mem_ball_self hr)
  have hΔ_ana : AnalyticAt ℂ (fun s => F s - F_refl s) 1 := hF.sub hF_refl_ana
  have hderiv_zero : ∀ j : ℕ, iteratedDeriv j (fun s => F s - F_refl s) 1 = 0 := by
    intro j
    have hsub := iteratedDeriv_sub (n := j)
      (hF.contDiffAt.of_le (m := (j : WithTop ℕ∞)) le_top)
      (hF_refl_ana.contDiffAt.of_le (m := (j : WithTop ℕ∞)) le_top)
    change iteratedDeriv j (F - F_refl) 1 = 0
    rw [hsub]
    have hrefl_j : iteratedDeriv j F_refl 1 =
        (-1 : ℂ) * (-1 : ℂ) ^ j * starRingEnd ℂ (iteratedDeriv j F 1) := by
      have h1 := iteratedDeriv_const_mul_conj_reflectOne_ball j (-1 : ℂ) hdiffOn 1
        (Metric.mem_ball_self hr)
      simpa [F_refl] using h1
    rw [hrefl_j]
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have hpow : (-1 : ℂ) * (-1 : ℂ) ^ (2 * k) = -1 := by rw [pow_mul]; norm_num
      rw [hpow, neg_one_mul, sub_neg_eq_add, Complex.add_conj, heven k]
      simp
    · have hpow : (-1 : ℂ) * (-1 : ℂ) ^ (2 * k + 1) = 1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow, one_mul, sub_eq_zero]
      exact (Complex.conj_eq_iff_im.mpr (hodd k)).symm
  have hord_top : analyticOrderAt (fun s => F s - F_refl s) 1 = ⊤ := by
    by_contra hne_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hle : ((n + 1 : ℕ) : ENat) ≤ analyticOrderAt (fun s => F s - F_refl s) 1 := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΔ_ana]
      intro i _
      exact hderiv_zero i
    rw [← hn] at hle
    exact Nat.not_succ_le_self n (ENat.natCast_le_natCast.mp hle)
  have hzero_ev : (fun s => F s - F_refl s) =ᶠ[𝓝 (1 : ℂ)] 0 :=
    analyticOrderAt_eq_top.mp hord_top
  filter_upwards [hzero_ev] with s hs
  exact sub_eq_zero.mp hs

lemma exists_entire_reflectOne_extension
    {H : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U)
    (hU_sub : {s : ℂ | 1 ≤ s.re} ⊆ U)
    (hH_diff : DifferentiableOn ℂ H U)
    (hH_loc : H =ᶠ[𝓝 (1 : ℂ)] (fun s => -starRingEnd ℂ (H (reflectOne s)))) :
    ∃ H_all : ℂ → ℂ, Differentiable ℂ H_all ∧
      (∀ s : ℂ, 1 ≤ s.re → H_all s = H s) ∧
      (∀ s : ℂ, s.re ≤ 1 → H_all s = -starRingEnd ℂ (H (reflectOne s))) := by
  have hex_ball : ∀ y : ℝ, ∃ ε : ℝ, 0 < ε ∧
      Metric.ball (1 + Complex.I * (y : ℂ)) ε ⊆ U := by
    intro y
    have hmem : (1 + Complex.I * (y : ℂ)) ∈ U := hU_sub (by simp)
    exact Metric.isOpen_iff.mp hU_open _ hmem
  choose ε hε_pos hε_sub using hex_ball
  let B : ℝ → Set ℂ := fun y => Metric.ball (1 + Complex.I * (y : ℂ)) (ε y)
  let Spine : Set ℂ := ⋃ y : ℝ, B y
  let V_plus : Set ℂ := {s : ℂ | 1 < s.re} ∪ Spine
  let V_minus : Set ℂ := reflectOne ⁻¹' V_plus
  have hSpine_open : IsOpen Spine := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hVp_open : IsOpen V_plus :=
    (isOpen_lt continuous_const Complex.continuous_re).union hSpine_open
  have hrefl_cont : Continuous reflectOne := by
    unfold reflectOne
    exact continuous_const.sub Complex.conjCLE.continuous
  have hVm_open : IsOpen V_minus := hVp_open.preimage hrefl_cont
  have hVp_sub_U : V_plus ⊆ U := by
    rintro s (hs | hs)
    · change 1 < s.re at hs
      exact hU_sub (show 1 ≤ s.re from le_of_lt hs)
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hs
      exact hε_sub y hy
  have hVp_half : {s : ℂ | 1 ≤ s.re} ⊆ V_plus := by
    intro s hs
    change 1 ≤ s.re at hs
    rcases lt_or_eq_of_le hs with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr (mem_iUnion.mpr ⟨s.im, ?_⟩)
      have hdecomp : s = 1 + Complex.I * (s.im : ℂ) := by
        apply Complex.ext <;> simp [← heq]
      dsimp [B]
      rw [← hdecomp]
      exact Metric.mem_ball_self (hε_pos s.im)
  have hVm_half : {s : ℂ | s.re ≤ 1} ⊆ V_minus := by
    intro s hs
    change s.re ≤ 1 at hs
    change reflectOne s ∈ V_plus
    apply hVp_half
    change 1 ≤ (reflectOne s).re
    rw [reflectOne_re]
    linarith
  have hSpine_refl : ∀ s ∈ Spine, reflectOne s ∈ Spine := by
    intro s hs
    obtain ⟨y, hy⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨y, reflectOne_mem_ball_vertical hy⟩
  have hinter : V_plus ∩ V_minus = Spine := by
    ext s
    constructor
    · rintro ⟨h1, h2⟩
      rcases h1 with hgt | hsp
      · rcases h2 with hgt' | hsp'
        · exfalso
          change 1 < (reflectOne s).re at hgt'
          rw [reflectOne_re] at hgt'
          change 1 < s.re at hgt
          linarith
        · simpa using hSpine_refl (reflectOne s) hsp'
      · exact hsp
    · intro hsp
      exact ⟨Or.inr hsp, Or.inr (hSpine_refl s hsp)⟩
  have hSpine_preconn : IsPreconnected Spine := by
    let L : Set ℂ := Set.range (fun y : ℝ => (1 : ℂ) + Complex.I * (y : ℂ))
    have hL_pre : IsPreconnected L :=
      isPreconnected_range (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
    have hLB_eq : (⋃ y : ℝ, L ∪ B y) = Spine := by
      ext s
      simp only [Spine, mem_iUnion, mem_union]
      constructor
      · rintro ⟨y, ⟨t, rfl⟩ | hby⟩
        · exact ⟨t, Metric.mem_ball_self (hε_pos t)⟩
        · exact ⟨y, hby⟩
      · rintro ⟨y, hby⟩
        exact ⟨y, Or.inr hby⟩
    rw [← hLB_eq]
    refine isPreconnected_iUnion ⟨(1 : ℂ), mem_iInter.mpr fun _ => Or.inl ⟨(0 : ℝ), by simp⟩⟩
      fun y => ?_
    exact hL_pre.union (1 + Complex.I * (y : ℂ)) ⟨y, rfl⟩
      (Metric.mem_ball_self (x := 1 + Complex.I * (y : ℂ)) (hε_pos y))
      (convex_ball (1 + Complex.I * (y : ℂ)) (ε y)).isPreconnected
  have h1_Spine : (1 : ℂ) ∈ Spine := by
    refine mem_iUnion.mpr ⟨(0 : ℝ), ?_⟩
    dsimp [B]
    simpa using Metric.mem_ball_self (x := (1 : ℂ)) (hε_pos 0)
  let H_refl : ℂ → ℂ := fun s => -starRingEnd ℂ (H (reflectOne s))
  have hHp_diff : DifferentiableOn ℂ H V_plus := hH_diff.mono hVp_sub_U
  have hHm_diff : DifferentiableOn ℂ H_refl V_minus :=
    differentiableOn_neg_conj_reflectOne hHp_diff hVp_open
  have heq_on_Spine : Set.EqOn H H_refl Spine := by
    have hana1 : AnalyticOnNhd ℂ H Spine :=
      (hHp_diff.mono subset_union_right).analyticOnNhd hSpine_open
    have hana2 : AnalyticOnNhd ℂ H_refl Spine :=
      (hHm_diff.mono (by rw [← hinter]; exact inter_subset_right)).analyticOnNhd hSpine_open
    exact hana1.eqOn_of_preconnected_of_eventuallyEq hana2 hSpine_preconn h1_Spine hH_loc
  let H_all : ℂ → ℂ := fun s => if 1 ≤ s.re then H s else H_refl s
  have h_on_Vp : Set.EqOn H_all H V_plus := by
    intro s hs
    dsimp [H_all]
    by_cases hre : 1 ≤ s.re
    · rw [ite_eq_left hre]
    · rw [ite_eq_right hre]
      have hsp : s ∈ Spine := by
        rcases hs with hgt | hsp
        · exfalso
          change 1 < s.re at hgt
          exact hre (le_of_lt hgt)
        · exact hsp
      exact (heq_on_Spine hsp).symm
  have h_on_Vm : Set.EqOn H_all H_refl V_minus := by
    intro s hs
    dsimp [H_all]
    by_cases hre : 1 ≤ s.re
    · rw [ite_eq_left hre]
      have hsp : s ∈ Spine := by
        rw [← hinter]
        exact ⟨hVp_half hre, hs⟩
      exact heq_on_Spine hsp
    · rw [ite_eq_right hre]
  refine ⟨H_all, fun s => ?_, fun s hs => h_on_Vp (hVp_half hs),
    fun s hs => h_on_Vm (hVm_half hs)⟩
  by_cases hre : 1 ≤ s.re
  · have hmem : s ∈ V_plus := hVp_half hre
    have hev : H_all =ᶠ[𝓝 s] H :=
      Filter.eventuallyEq_of_mem (hVp_open.mem_nhds hmem) h_on_Vp
    exact hev.differentiableAt_iff.mpr (hHp_diff.differentiableAt (hVp_open.mem_nhds hmem))
  · have hle : s.re ≤ 1 := le_of_not_ge hre
    have hmem : s ∈ V_minus := hVm_half hle
    have hev : H_all =ᶠ[𝓝 s] H_refl :=
      Filter.eventuallyEq_of_mem (hVm_open.mem_nhds hmem) h_on_Vm
    exact hev.differentiableAt_iff.mpr (hHm_diff.differentiableAt (hVm_open.mem_nhds hmem))


/-! ## 4. Proof of Headline Theorem 1 (`single_probe_oriented_satake_injectivity`) -/

lemma prime_pow_inj_pair {p₁ k₁ p₂ k₂ : ℕ}
    (hp₁ : Nat.Prime p₁) (hk₁ : 1 ≤ k₁) (hp₂ : Nat.Prime p₂) (_hk₂ : 1 ≤ k₂)
    (heq : p₁ ^ k₁ = p₂ ^ k₂) : (p₁, k₁) = (p₂, k₂) := by
  have hdvd : p₁ ∣ p₂ ^ k₂ := by
    rw [← heq]
    exact dvd_pow_self p₁ (by omega)
  have hp_eq : p₁ = p₂ :=
    (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
  subst hp_eq
  exact Prod.ext rfl (Nat.pow_right_injective hp₁.two_le heq)

lemma log_sq_le_sixty_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 64 * x ^ (1 / 4 : ℝ) := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : (1 / 8 : ℝ) * Real.log x ≤ x ^ (1 / 8 : ℝ) := by
    have hr_pos : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    have hlog_r : Real.log (x ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) * Real.log x :=
      Real.log_rpow hx_pos (1 / 8 : ℝ)
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  have h2 : Real.log x ≤ 8 * x ^ (1 / 8 : ℝ) := by linarith
  have hsq : (Real.log x) ^ 2 ≤ (8 * x ^ (1 / 8 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg h2 2
  have hrpow_sq : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
    norm_num
  nlinarith [hsq, hrpow_sq]

def kernelMajorant (M : ℝ) (pk : ℕ × ℕ) : ℝ :=
  if Nat.Prime pk.1 ∧ 1 ≤ pk.2 then
    64 * M * ((pk.1 ^ pk.2 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ))
  else 0

lemma kernelMajorant_nonneg {M : ℝ} (hM : 0 ≤ M) (pk : ℕ × ℕ) :
    0 ≤ kernelMajorant M pk := by
  unfold kernelMajorant
  split_ifs
  · exact mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · exact le_rfl

lemma summable_kernelMajorant {M : ℝ} (hM : 0 ≤ M) :
    Summable (kernelMajorant M) := by
  let g : ℕ → ℝ := fun n => 64 * M * (n : ℝ) ^ (-(5 / 4 : ℝ))
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := fun n =>
    mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hg_sum : Summable g :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left (64 * M)
  refine summable_of_sum_le (c := ∑' n, g n) (fun pk => kernelMajorant_nonneg hM pk) (fun F => ?_)
  let F' : Finset (ℕ × ℕ) := F.filter (fun pk => Nat.Prime pk.1 ∧ 1 ≤ pk.2)
  have hsum_eq : ∑ pk ∈ F, kernelMajorant M pk = ∑ pk ∈ F', g (pk.1 ^ pk.2) := by
    dsimp [kernelMajorant, F', g]
    rw [Finset.sum_filter]
  have hinj : Set.InjOn (fun pk : ℕ × ℕ => pk.1 ^ pk.2) (F' : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact prime_pow_inj_pair ha'.1 ha'.2 hb'.1 hb'.2 hab
  rw [hsum_eq, ← Finset.sum_image hinj]
  exact hg_sum.sum_le_tsum (F'.image (fun pk => pk.1 ^ pk.2)) (fun n _ => hg_nonneg n)

def kernelDirichletTerm (A : PairCorrelationKernel) (s : ℂ) (pk : ℕ × ℕ) : ℂ :=
  if Nat.Prime pk.1 ∧ pk.1 ∉ A.omitted ∧ 1 ≤ pk.2 then
    ((Real.log pk.1 : ℂ) ^ 2) * A.groupedCoeff pk.1 pk.2 *
      (starRingEnd ℂ (A.probeChar pk.1)) ^ pk.2 *
      ((pk.1 : ℂ) ^ (-(pk.2 : ℂ) * s))
  else 0

lemma norm_kernelDirichletTerm_le (A : PairCorrelationKernel) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ p k : ℕ, Nat.Prime p → p ∉ A.omitted → 1 ≤ k →
      ‖A.groupedCoeff p k‖ ≤ M * (p : ℝ) ^ ((k : ℝ) / 2))
    {s : ℂ} (hs : 2 ≤ s.re) {N : ℕ} (hN_pos : 1 ≤ N) {pk : ℕ × ℕ}
    (hN : Nat.Prime pk.1 ∧ pk.1 ∉ A.omitted ∧ 1 ≤ pk.2 → N ≤ pk.1 ^ pk.2) :
    ‖kernelDirichletTerm A s pk‖ ≤ kernelMajorant M pk * (N : ℝ) ^ (-(s.re - 2)) := by
  unfold kernelDirichletTerm
  by_cases hc : Nat.Prime pk.1 ∧ pk.1 ∉ A.omitted ∧ 1 ≤ pk.2
  · rw [ite_eq_left hc]
    rcases pk with ⟨p, k⟩
    dsimp only at hc hN ⊢
    rcases hc with ⟨hp, hnot, hk⟩
    have hN_le : N ≤ p ^ k := hN ⟨hp, hnot, hk⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    let valX : ℝ := ((p ^ k : ℕ) : ℝ)
    have hX_eq : valX = (p : ℝ) ^ (k : ℝ) := by
      change ((p ^ k : ℕ) : ℝ) = (p : ℝ) ^ (k : ℝ)
      rw [Nat.cast_pow, Real.rpow_natCast]
    have hX_pos : 0 < valX := by
      change (0 : ℝ) < ((p ^ k : ℕ) : ℝ)
      exact_mod_cast Nat.pow_pos hp.pos
    have hp_le_X : (p : ℝ) ≤ valX := by
      change (p : ℝ) ≤ ((p ^ k : ℕ) : ℝ)
      exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) p
    have hlog_bd : ‖((Real.log p : ℂ) ^ 2)‖ ≤ 64 * valX ^ (1 / 4 : ℝ) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp_ge_one)]
      calc
        (Real.log p) ^ 2 ≤ 64 * (p : ℝ) ^ (1 / 4 : ℝ) :=
          log_sq_le_sixty_four_rpow_quarter hp_ge_one
        _ ≤ 64 * valX ^ (1 / 4 : ℝ) := by gcongr
    have hcoeff_bd : ‖A.groupedCoeff p k‖ ≤ M * valX ^ (1 / 2 : ℝ) := by
      have h1 := hM p k hp hnot hk
      have h2 : (p : ℝ) ^ ((k : ℝ) / 2) = valX ^ (1 / 2 : ℝ) := by
        rw [hX_eq, ← Real.rpow_mul hp_pos.le]
        ring_nf
      rwa [h2] at h1
    have hprobe_bd : ‖(starRingEnd ℂ (A.probeChar p)) ^ k‖ ≤ 1 := by
      rw [norm_pow, RingHomIsometric.norm_map]
      exact pow_le_one₀ (norm_nonneg _) (A.probe_norm_le_one p)
    have hcpow_bd : ‖(p : ℂ) ^ (-(k : ℂ) * s)‖ ≤ valX ^ (-2 : ℝ) * (N : ℝ) ^ (-(s.re - 2)) := by
      have hcast_p : (p : ℂ) = ((p : ℝ) : ℂ) := rfl
      rw [hcast_p, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hre_eq : (-(k : ℂ) * s).re = (k : ℝ) * ((-2 : ℝ) + (-(s.re - 2))) := by
        simp
        ring
      rw [hre_eq, Real.rpow_mul hp_pos.le, ← hX_eq, Real.rpow_add hX_pos]
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN_le_r : (N : ℝ) ≤ valX := by
        change (N : ℝ) ≤ ((p ^ k : ℕ) : ℝ)
        exact_mod_cast hN_le
      have hN_rpow : valX ^ (-(s.re - 2)) ≤ (N : ℝ) ^ (-(s.re - 2)) :=
        Real.rpow_le_rpow_of_nonpos hN_pos_r hN_le_r (by linarith)
      exact mul_le_mul_of_nonneg_left hN_rpow (Real.rpow_nonneg hX_pos.le _)
    rw [norm_mul, norm_mul, norm_mul]
    have hprod1 : ‖((Real.log p : ℂ) ^ 2)‖ * ‖A.groupedCoeff p k‖ ≤
        (64 * valX ^ (1 / 4 : ℝ)) * (M * valX ^ (1 / 2 : ℝ)) :=
      mul_le_mul hlog_bd hcoeff_bd (norm_nonneg _) (by positivity)
    have hprod2 : ‖((Real.log p : ℂ) ^ 2)‖ * ‖A.groupedCoeff p k‖ *
        ‖(starRingEnd ℂ (A.probeChar p)) ^ k‖ ≤
        (64 * valX ^ (1 / 4 : ℝ)) * (M * valX ^ (1 / 2 : ℝ)) * 1 :=
      mul_le_mul hprod1 hprobe_bd (norm_nonneg _) (by positivity)
    have hprod3 : ‖((Real.log p : ℂ) ^ 2)‖ * ‖A.groupedCoeff p k‖ *
        ‖(starRingEnd ℂ (A.probeChar p)) ^ k‖ * ‖(p : ℂ) ^ (-(k : ℂ) * s)‖ ≤
        ((64 * valX ^ (1 / 4 : ℝ)) * (M * valX ^ (1 / 2 : ℝ)) * 1) *
          (valX ^ (-2 : ℝ) * (N : ℝ) ^ (-(s.re - 2))) :=
      mul_le_mul hprod2 hcpow_bd (norm_nonneg _) (by positivity)
    have hkm : kernelMajorant M (p, k) = 64 * M * valX ^ (-(5 / 4 : ℝ)) := by
      unfold kernelMajorant
      rw [ite_eq_left ⟨hp, hk⟩]
    have hexp : ((64 * valX ^ (1 / 4 : ℝ)) * (M * valX ^ (1 / 2 : ℝ)) * 1) *
        (valX ^ (-2 : ℝ) * (N : ℝ) ^ (-(s.re - 2))) =
        (64 * M * valX ^ (-(5 / 4 : ℝ))) * (N : ℝ) ^ (-(s.re - 2)) := by
      have hx_comb : valX ^ (1 / 4 : ℝ) * valX ^ (1 / 2 : ℝ) * valX ^ (-2 : ℝ) =
          valX ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
        norm_num
      calc
        ((64 * valX ^ (1 / 4 : ℝ)) * (M * valX ^ (1 / 2 : ℝ)) * 1) *
            (valX ^ (-2 : ℝ) * (N : ℝ) ^ (-(s.re - 2)))
            = 64 * M * (valX ^ (1 / 4 : ℝ) * valX ^ (1 / 2 : ℝ) * valX ^ (-2 : ℝ)) *
                (N : ℝ) ^ (-(s.re - 2)) := by ring
        _ = (64 * M * valX ^ (-(5 / 4 : ℝ))) * (N : ℝ) ^ (-(s.re - 2)) := by rw [hx_comb]
    rw [hkm, ← hexp]
    exact hprod3
  · rw [ite_eq_right hc, norm_zero]
    exact mul_nonneg (kernelMajorant_nonneg hM_nonneg pk) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma summable_norm_kernelDirichletTerm (A : PairCorrelationKernel) {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ p k : ℕ, Nat.Prime p → p ∉ A.omitted → 1 ≤ k →
      ‖A.groupedCoeff p k‖ ≤ M * (p : ℝ) ^ ((k : ℝ) / 2))
    {s : ℂ} (hs : 2 ≤ s.re) :
    Summable (fun pk => ‖kernelDirichletTerm A s pk‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pk => ?_)
    ((summable_kernelMajorant hM_nonneg).mul_right ((2 : ℝ) ^ (-(s.re - 2))))
  refine norm_kernelDirichletTerm_le A hM_nonneg hM hs (by decide : 1 ≤ 2) ?_
  rintro ⟨hp, _, hk⟩
  exact le_trans hp.two_le (Nat.le_self_pow (by omega : pk.2 ≠ 0) pk.1)

lemma regKernel_uniform_bound_ge_two (A : PairCorrelationKernel) :
    ∃ C_reg : ℝ, 0 < C_reg ∧ ∀ s : ℂ, 2 ≤ s.re → ‖A.regKernel s‖ ≤ C_reg := by
  obtain ⟨M, hM_nonneg, hM⟩ := A.coeff_bound
  let W : ℝ := ∑' pk, kernelMajorant M pk
  have hW_nonneg : 0 ≤ W := tsum_nonneg (kernelMajorant_nonneg hM_nonneg)
  refine ⟨W + ‖A.overlapResidue‖ + 1, by positivity, fun s hs => ?_⟩
  have hs_gt : 1 < s.re := by linarith
  have hsum : HasSum (kernelDirichletTerm A s) (A.regKernel s + A.overlapResidue / (s - 1) ^ 2) :=
    A.dirichlet_eq s hs_gt
  have hreg_eq : A.regKernel s =
      (∑' pk, kernelDirichletTerm A s pk) - A.overlapResidue / (s - 1) ^ 2 := by
    rw [hsum.tsum_eq]
    ring
  have htsum_bd : ‖∑' pk, kernelDirichletTerm A s pk‖ ≤ W := by
    have h1 := norm_tsum_le_tsum_norm (summable_norm_kernelDirichletTerm A hM_nonneg hM hs)
    have h2 : (∑' pk, ‖kernelDirichletTerm A s pk‖) ≤ ∑' pk, kernelMajorant M pk := by
      refine Summable.tsum_le_tsum (fun pk => ?_)
        (summable_norm_kernelDirichletTerm A hM_nonneg hM hs) (summable_kernelMajorant hM_nonneg)
      have hterm := norm_kernelDirichletTerm_le A hM_nonneg hM hs (N := 2) (by decide)
        (fun ⟨hp, _, hk⟩ => le_trans hp.two_le (Nat.le_self_pow (by omega : pk.2 ≠ 0) pk.1))
      have hrpow_le : (2 : ℝ) ^ (-(s.re - 2)) ≤ 1 := by
        calc
          (2 : ℝ) ^ (-(s.re - 2)) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 := Real.rpow_zero 2
      calc
        ‖kernelDirichletTerm A s pk‖ ≤ kernelMajorant M pk * (2 : ℝ) ^ (-(s.re - 2)) := hterm
        _ ≤ kernelMajorant M pk * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le (kernelMajorant_nonneg hM_nonneg pk)
        _ = kernelMajorant M pk := mul_one _
    exact h1.trans h2
  have hres_bd : ‖A.overlapResidue / (s - 1) ^ 2‖ ≤ ‖A.overlapResidue‖ := by
    rw [norm_div, norm_pow]
    have hsm1 : 1 ≤ ‖s - 1‖ := by
      have hre : 1 ≤ (s - 1).re := by simp; linarith
      exact hre.trans (Complex.re_le_norm (s - 1))
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hsm1)
  rw [hreg_eq]
  have hsub := norm_sub_le (∑' pk, kernelDirichletTerm A s pk) (A.overlapResidue / (s - 1) ^ 2)
  linarith

lemma poly_eq_zero_of_nat_shift_decay (Q : ℂ[X]) {C : ℝ} {D : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ m : ℕ,
      ‖Q.eval ((m + 2 : ℕ) : ℂ)‖ ≤ C * (1 + ((m + 2 : ℕ) : ℝ)) ^ D * (2 : ℝ) ^ (-(m : ℝ))) :
    Q = 0 := by
  have hlim_norm : Tendsto (fun m : ℕ => ‖Q.eval ((m + 2 : ℕ) : ℂ)‖) atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ => (C * (4 : ℝ) ^ D) * ((m : ℝ) ^ D / (2 : ℝ) ^ m))
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_const_div_const_pow_of_one_lt D (by norm_num : (1 : ℝ) < 2)).const_mul
        (C * (4 : ℝ) ^ D)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hbase : 1 + ((m + 2 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
      push_cast
      linarith
    have hpow : (1 + ((m + 2 : ℕ) : ℝ)) ^ D ≤ (4 : ℝ) ^ D * (m : ℝ) ^ D := by
      calc
        (1 + ((m + 2 : ℕ) : ℝ)) ^ D ≤ (4 * (m : ℝ)) ^ D :=
          pow_le_pow_left₀ (by positivity) hbase D
        _ = (4 : ℝ) ^ D * (m : ℝ) ^ D := mul_pow 4 (m : ℝ) D
    have hrpow : (2 : ℝ) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m)⁻¹ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    calc
      ‖Q.eval ((m + 2 : ℕ) : ℂ)‖ ≤ C * (1 + ((m + 2 : ℕ) : ℝ)) ^ D * (2 : ℝ) ^ (-(m : ℝ)) :=
        hbd m
      _ ≤ C * ((4 : ℝ) ^ D * (m : ℝ) ^ D) * ((2 : ℝ) ^ m)⁻¹ := by
        rw [hrpow]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC) (by positivity)
      _ = (C * (4 : ℝ) ^ D) * ((m : ℝ) ^ D / (2 : ℝ) ^ m) := by
        rw [div_eq_mul_inv]
        ring
  let d : ℕ := Q.natDegree
  let x : ℕ → ℂ := fun m => ((m + 2 : ℕ) : ℂ)
  have hdiv_zero : Tendsto (fun m : ℕ => Q.eval (x m) / (x m) ^ d) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun m => ?_)
    rw [norm_div, norm_pow]
    have hxm : 1 ≤ ‖x m‖ := by
      dsimp [x]
      rw [Complex.norm_natCast]
      exact_mod_cast (by omega : 1 ≤ m + 2)
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hxm)
  have hdiv_lead : Tendsto (fun m : ℕ => Q.eval (x m) / (x m) ^ d) atTop (𝓝 Q.leadingCoeff) := by
    have hterm_lim : ∀ i ∈ Finset.range d,
        Tendsto (fun m : ℕ => Q.coeff i * ((x m) ^ i / (x m) ^ d)) atTop (𝓝 (0 : ℂ)) := by
      intro i hi
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hi_lt : i < d := Finset.mem_range.mp hi
      have h1_lim : Tendsto (fun m : ℕ => ‖Q.coeff i‖ / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hbase := (tendsto_const_div_pow ‖Q.coeff i‖ 1 one_ne_zero).comp
          (tendsto_add_atTop_nat 2)
        simpa [Function.comp_def] using hbase
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_lim
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun m => ?_)
      rw [norm_mul, norm_div, norm_pow, norm_pow]
      have hxm_eq : ‖x m‖ = ((m + 2 : ℕ) : ℝ) := by
        dsimp [x]
        exact Complex.norm_natCast (m + 2)
      rw [hxm_eq]
      have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hpow_le : ((m + 2 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ i ≤ ((m + 2 : ℕ) : ℝ) ^ d := by
        have hsub : d = (d - i) + i := (Nat.sub_add_cancel hi_lt.le).symm
        rw [hsub, pow_add]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.le_self_pow (by omega : d - i ≠ 0) (m + 2)
      have hdiv_le : ((m + 2 : ℕ) : ℝ) ^ i / ((m + 2 : ℕ) : ℝ) ^ d ≤
          1 / ((m + 2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (pow_pos hpos d) hpos]
        linarith
      calc
        ‖Q.coeff i‖ * (((m + 2 : ℕ) : ℝ) ^ i / ((m + 2 : ℕ) : ℝ) ^ d)
            ≤ ‖Q.coeff i‖ * (1 / ((m + 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
        _ = ‖Q.coeff i‖ / ((m + 2 : ℕ) : ℝ) := mul_one_div _ _
    have hsum0 : Tendsto (fun m : ℕ => ∑ i ∈ Finset.range d, Q.coeff i * ((x m) ^ i / (x m) ^ d))
        atTop (𝓝 (0 : ℂ)) := by
      simpa using tendsto_finsetSum (Finset.range d) hterm_lim
    have hsum_lim : Tendsto
        (fun m : ℕ => (∑ i ∈ Finset.range d, Q.coeff i * ((x m) ^ i / (x m) ^ d)) + Q.leadingCoeff)
        atTop (𝓝 Q.leadingCoeff) := by
      simpa using hsum0.add (tendsto_const_nhds (x := Q.leadingCoeff))
    refine hsum_lim.congr fun m => ?_
    have hxm_ne : x m ≠ 0 := by
      dsimp [x]
      exact_mod_cast (by omega : m + 2 ≠ 0)
    have hpow_ne : (x m) ^ d ≠ 0 := pow_ne_zero d hxm_ne
    have heval : Q.eval (x m) =
        (∑ i ∈ Finset.range d, Q.coeff i * (x m) ^ i) + Q.leadingCoeff * (x m) ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
    rw [heval, add_div, mul_div_cancel_right₀ _ hpow_ne, Finset.sum_div]
    simp only [mul_div_assoc]
  exact Polynomial.leadingCoeff_eq_zero.mp (tendsto_nhds_unique hdiv_lead hdiv_zero)

/-- Core analytic rigidity theorem: equality of `Re(C_{2k})` and `Im(C_{2k+1})` (with matching
omitted set, nonvanishing probe character, and matching leading overlap residue), even in the
presence of arbitrary finite sets of shifted boundary poles on `Re(s) = 1 \ {1}`, forces equality
of all grouped prime-power coefficients outside `omitted`. -/
theorem groupedCoeff_eq_of_secondaryConst_re_im_eq
    (A₁ A₂ : PairCorrelationKernel)
    (h_omitted : A₁.omitted = A₂.omitted)
    (h_probe_eq : A₁.probeChar = A₂.probeChar)
    (h_probe_ne : ∀ p : ℕ, Nat.Prime p → p ∉ A₁.omitted → A₁.probeChar p ≠ 0)
    (h_res : A₁.overlapResidue = A₂.overlapResidue)
    (heven : ∀ k : ℕ, (A₁.secondaryConst (2 * k)).re = (A₂.secondaryConst (2 * k)).re)
    (hodd : ∀ k : ℕ, (A₁.secondaryConst (2 * k + 1)).im = (A₂.secondaryConst (2 * k + 1)).im) :
    ∀ p k : ℕ, Nat.Prime p → p ∉ A₁.omitted → 1 ≤ k →
      A₁.groupedCoeff p k = A₂.groupedCoeff p k := by
  let B₁ : ℂ → ℂ := boundaryClearPoly A₁.shiftedPoles A₁.shiftedPoleOrder
  let B₂ : ℂ → ℂ := boundaryClearPoly A₂.shiftedPoles A₂.shiftedPoleOrder
  let F_reg : ℂ → ℂ := fun s => A₁.regKernel s - A₂.regKernel s
  have hF_ana : AnalyticAt ℂ F_reg 1 := A₁.analyticAt_reg_one.sub A₂.analyticAt_reg_one
  have hF_even : ∀ k : ℕ, (iteratedDeriv (2 * k) F_reg 1).re = 0 := by
    intro k
    have hsub := iteratedDeriv_sub (n := 2 * k)
      (A₁.analyticAt_reg_one.contDiffAt.of_le (m := ((2 * k : ℕ) : WithTop ℕ∞)) le_top)
      (A₂.analyticAt_reg_one.contDiffAt.of_le (m := ((2 * k : ℕ) : WithTop ℕ∞)) le_top)
    change (iteratedDeriv (2 * k) (A₁.regKernel - A₂.regKernel) 1).re = 0
    rw [hsub, Complex.sub_re]
    have hsec := heven k
    unfold PairCorrelationKernel.secondaryConst at hsec
    have hfac_ne : (Nat.factorial (2 * k) : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.factorial_ne_zero (2 * k)
    have hdiv_re : ∀ z : ℂ, (z / (Nat.factorial (2 * k) : ℂ)).re =
        z.re / (Nat.factorial (2 * k) : ℝ) := by
      intro z
      rw [div_eq_mul_inv]
      have hcast : ((Nat.factorial (2 * k) : ℂ))⁻¹ = (((Nat.factorial (2 * k) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, mul_comm, Complex.re_ofReal_mul, div_eq_inv_mul]
    rw [hdiv_re, hdiv_re] at hsec
    have heq_re : (iteratedDeriv (2 * k) A₁.regKernel 1).re =
        (iteratedDeriv (2 * k) A₂.regKernel 1).re :=
      (div_left_inj' hfac_ne).mp hsec
    linarith
  have hF_odd : ∀ k : ℕ, (iteratedDeriv (2 * k + 1) F_reg 1).im = 0 := by
    intro k
    have hsub := iteratedDeriv_sub (n := 2 * k + 1)
      (A₁.analyticAt_reg_one.contDiffAt.of_le (m := ((2 * k + 1 : ℕ) : WithTop ℕ∞)) le_top)
      (A₂.analyticAt_reg_one.contDiffAt.of_le (m := ((2 * k + 1 : ℕ) : WithTop ℕ∞)) le_top)
    change (iteratedDeriv (2 * k + 1) (A₁.regKernel - A₂.regKernel) 1).im = 0
    rw [hsub, Complex.sub_im]
    have hsec := hodd k
    unfold PairCorrelationKernel.secondaryConst at hsec
    have hfac_ne : (Nat.factorial (2 * k + 1) : ℝ) ≠ 0 :=
      by exact_mod_cast Nat.factorial_ne_zero (2 * k + 1)
    have hdiv_im : ∀ z : ℂ, (z / (Nat.factorial (2 * k + 1) : ℂ)).im =
        z.im / (Nat.factorial (2 * k + 1) : ℝ) := by
      intro z
      rw [div_eq_mul_inv]
      have hcast : ((Nat.factorial (2 * k + 1) : ℂ))⁻¹ =
          (((Nat.factorial (2 * k + 1) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, mul_comm, Complex.im_ofReal_mul, div_eq_inv_mul]
    rw [hdiv_im, hdiv_im] at hsec
    have heq_im : (iteratedDeriv (2 * k + 1) A₁.regKernel 1).im =
        (iteratedDeriv (2 * k + 1) A₂.regKernel 1).im :=
      (div_left_inj' hfac_ne).mp hsec
    linarith
  have hF_loc : F_reg =ᶠ[𝓝 (1 : ℂ)] (fun s => -starRingEnd ℂ (F_reg (reflectOne s))) :=
    eventuallyEq_neg_conj_reflectOne_of_deriv_re_im hF_ana hF_even hF_odd
  let U : Set ℂ := A₁.domain ∩ A₂.domain
  have hU_open : IsOpen U := A₁.isOpen_domain.inter A₂.isOpen_domain
  have hU_sub : {s : ℂ | 1 ≤ s.re} ⊆ U :=
    subset_inter A₁.closedHalfPlane_subset A₂.closedHalfPlane_subset
  let H_plus : ℂ → ℂ := fun s => B₂ s * A₁.clearedKernel s - B₁ s * A₂.clearedKernel s
  have hH_diff : DifferentiableOn ℂ H_plus U := by
    have hdB₁ : DifferentiableOn ℂ B₁ U :=
      (differentiable_boundaryClearPoly A₁.shiftedPoles A₁.shiftedPoleOrder).differentiableOn
    have hdB₂ : DifferentiableOn ℂ B₂ U :=
      (differentiable_boundaryClearPoly A₂.shiftedPoles A₂.shiftedPoleOrder).differentiableOn
    exact (hdB₂.mul (A₁.differentiableOn_cleared.mono inter_subset_left)).sub
      (hdB₁.mul (A₂.differentiableOn_cleared.mono inter_subset_right))
  have hH_eq_near_one : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), H_plus s = B₁ s * B₂ s * F_reg s := by
    have h1U : (1 : ℂ) ∈ U := hU_sub (by simp)
    filter_upwards [hU_open.mem_nhds h1U,
      boundaryClearPoly_eventually_ne_zero_at_one A₁.zero_notMem_shiftedPoles,
      boundaryClearPoly_eventually_ne_zero_at_one A₂.zero_notMem_shiftedPoles] with s hsU hne₁ hne₂
    dsimp [H_plus, B₁, B₂, F_reg]
    rw [A₁.cleared_eq s hsU.1 hne₁, A₂.cleared_eq s hsU.2 hne₂]
    ring
  have hrefl_tendsto_one : Tendsto reflectOne (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
    have hc : Continuous reflectOne := continuous_const.sub Complex.conjCLE.continuous
    simpa [reflectOne_one] using hc.tendsto (1 : ℂ)
  have hH_loc : H_plus =ᶠ[𝓝 (1 : ℂ)] (fun s => -starRingEnd ℂ (H_plus (reflectOne s))) := by
    filter_upwards [hH_eq_near_one, hrefl_tendsto_one.eventually hH_eq_near_one, hF_loc] with
      s hs hs_refl hFs
    rw [hs, hs_refl, map_mul, map_mul,
      boundaryClearPoly_reflectOne A₁.shiftedPoles A₁.shiftedPoleOrder s,
      boundaryClearPoly_reflectOne A₂.shiftedPoles A₂.shiftedPoleOrder s]
    dsimp [B₁, B₂] at *
    calc
      B₁ s * B₂ s * F_reg s
          = B₁ s * B₂ s * (-starRingEnd ℂ (F_reg (reflectOne s))) := by rw [hFs]
      _ = -(B₁ s * B₂ s * starRingEnd ℂ (F_reg (reflectOne s))) := by ring
  obtain ⟨H_all, hH_entire, hH_right, hH_left⟩ :=
    exists_entire_reflectOne_extension hU_open hU_sub hH_diff hH_loc
  obtain ⟨CB₁, hCB₁_pos, hCB₁⟩ := boundaryClearPoly_poly_bound A₁.shiftedPoles A₁.shiftedPoleOrder
  obtain ⟨CB₂, hCB₂_pos, hCB₂⟩ := boundaryClearPoly_poly_bound A₂.shiftedPoles A₂.shiftedPoleOrder
  obtain ⟨CS₁, K₁, hCS₁_pos, hCS₁⟩ := A₁.poly_growth_strip
  obtain ⟨CS₂, K₂, hCS₂_pos, hCS₂⟩ := A₂.poly_growth_strip
  obtain ⟨CR₁, hCR₁_pos, hCR₁⟩ := regKernel_uniform_bound_ge_two A₁
  obtain ⟨CR₂, hCR₂_pos, hCR₂⟩ := regKernel_uniform_bound_ge_two A₂
  let D₁ : ℕ := 2 * A₁.shiftedPoleOrder * A₁.shiftedPoles.card
  let D₂ : ℕ := 2 * A₂.shiftedPoleOrder * A₂.shiftedPoles.card
  let D_tot : ℕ := D₁ + D₂ + K₁ + K₂
  let C_half : ℝ := CB₂ * CS₁ + CB₁ * CS₂ + CB₁ * CB₂ * (CR₁ + CR₂)
  have hC_half_pos : 0 < C_half := by positivity
  have hH_plus_bound : ∀ s : ℂ, 1 ≤ s.re → ‖H_plus s‖ ≤ C_half * (1 + ‖s‖) ^ D_tot := by
    intro s hs_ge
    have h1s : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    by_cases hs_le : s.re ≤ 2
    · have hterm1 : ‖B₂ s * A₁.clearedKernel s‖ ≤
          (CB₂ * CS₁) * (1 + ‖s‖) ^ (D₂ + K₁) := by
        rw [norm_mul, pow_add]
        calc
          ‖B₂ s‖ * ‖A₁.clearedKernel s‖
              ≤ (CB₂ * (1 + ‖s‖) ^ D₂) * (CS₁ * (1 + ‖s‖) ^ K₁) :=
                mul_le_mul (hCB₂ s) (hCS₁ s hs_ge hs_le) (norm_nonneg _) (by positivity)
          _ = (CB₂ * CS₁) * ((1 + ‖s‖) ^ D₂ * (1 + ‖s‖) ^ K₁) := by ring
      have hterm2 : ‖B₁ s * A₂.clearedKernel s‖ ≤
          (CB₁ * CS₂) * (1 + ‖s‖) ^ (D₁ + K₂) := by
        rw [norm_mul, pow_add]
        calc
          ‖B₁ s‖ * ‖A₂.clearedKernel s‖
              ≤ (CB₁ * (1 + ‖s‖) ^ D₁) * (CS₂ * (1 + ‖s‖) ^ K₂) :=
                mul_le_mul (hCB₁ s) (hCS₂ s hs_ge hs_le) (norm_nonneg _) (by positivity)
          _ = (CB₁ * CS₂) * ((1 + ‖s‖) ^ D₁ * (1 + ‖s‖) ^ K₂) := by ring
      have hpow1 : (1 + ‖s‖) ^ (D₂ + K₁) ≤ (1 + ‖s‖) ^ D_tot :=
        pow_le_pow_right₀ h1s (by dsimp [D_tot]; omega)
      have hpow2 : (1 + ‖s‖) ^ (D₁ + K₂) ≤ (1 + ‖s‖) ^ D_tot :=
        pow_le_pow_right₀ h1s (by dsimp [D_tot]; omega)
      have hsub := norm_sub_le (B₂ s * A₁.clearedKernel s) (B₁ s * A₂.clearedKernel s)
      have h3 : 0 ≤ CB₁ * CB₂ * (CR₁ + CR₂) * (1 + ‖s‖) ^ D_tot := by positivity
      dsimp [H_plus, C_half]
      nlinarith [mul_le_mul_of_nonneg_left hpow1 (by positivity : 0 ≤ CB₂ * CS₁),
        mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ CB₁ * CS₂)]
    · have hs2 : 2 ≤ s.re := le_of_not_ge hs_le
      have hsU : s ∈ U := hU_sub hs_ge
      have hne1 : ∀ t ∈ A₁.shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ) := by
        intro t _ heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith
      have hne2 : ∀ t ∈ A₂.shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ) := by
        intro t _ heq
        have hre := congrArg Complex.re heq
        simp at hre
        linarith
      have hHeq : H_plus s = B₁ s * B₂ s * (A₁.regKernel s - A₂.regKernel s) := by
        dsimp [H_plus, B₁, B₂]
        rw [A₁.cleared_eq s hsU.1 hne1, A₂.cleared_eq s hsU.2 hne2]
        ring
      rw [hHeq, norm_mul, norm_mul]
      have hreg_diff : ‖A₁.regKernel s - A₂.regKernel s‖ ≤ CR₁ + CR₂ :=
        (norm_sub_le _ _).trans (add_le_add (hCR₁ s hs2) (hCR₂ s hs2))
      have hB_prod : ‖B₁ s‖ * ‖B₂ s‖ ≤ (CB₁ * CB₂) * (1 + ‖s‖) ^ (D₁ + D₂) := by
        rw [pow_add]
        calc
          ‖B₁ s‖ * ‖B₂ s‖ ≤ (CB₁ * (1 + ‖s‖) ^ D₁) * (CB₂ * (1 + ‖s‖) ^ D₂) :=
            mul_le_mul (hCB₁ s) (hCB₂ s) (norm_nonneg _) (by positivity)
          _ = (CB₁ * CB₂) * ((1 + ‖s‖) ^ D₁ * (1 + ‖s‖) ^ D₂) := by ring
      have hpow : (1 + ‖s‖) ^ (D₁ + D₂) ≤ (1 + ‖s‖) ^ D_tot :=
        pow_le_pow_right₀ h1s (by dsimp [D_tot]; omega)
      have htot : ‖B₁ s‖ * ‖B₂ s‖ * ‖A₁.regKernel s - A₂.regKernel s‖ ≤
          (CB₁ * CB₂ * (CR₁ + CR₂)) * (1 + ‖s‖) ^ D_tot := by
        calc
          ‖B₁ s‖ * ‖B₂ s‖ * ‖A₁.regKernel s - A₂.regKernel s‖
              ≤ ((CB₁ * CB₂) * (1 + ‖s‖) ^ (D₁ + D₂)) * (CR₁ + CR₂) :=
                mul_le_mul hB_prod hreg_diff (norm_nonneg _) (by positivity)
          _ = (CB₁ * CB₂ * (CR₁ + CR₂)) * (1 + ‖s‖) ^ (D₁ + D₂) := by ring
          _ ≤ (CB₁ * CB₂ * (CR₁ + CR₂)) * (1 + ‖s‖) ^ D_tot :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
      have hnonneg_extra : 0 ≤ (CB₂ * CS₁ + CB₁ * CS₂) * (1 + ‖s‖) ^ D_tot := by positivity
      dsimp [C_half]
      linarith
  have hH_bigO : H_all =O[cobounded ℂ] (· ^ D_tot) := by
    rw [isBigO_iff]
    refine ⟨C_half * (6 : ℝ) ^ D_tot, ?_⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with
      s hs_norm
    rw [norm_pow]
    by_cases hre : 1 ≤ s.re
    · rw [hH_right s hre]
      have h1 : 1 + ‖s‖ ≤ 6 * ‖s‖ := by linarith
      have h2 : (1 + ‖s‖) ^ D_tot ≤ (6 : ℝ) ^ D_tot * ‖s‖ ^ D_tot := by
        calc
          (1 + ‖s‖) ^ D_tot ≤ (6 * ‖s‖) ^ D_tot := pow_le_pow_left₀ (by positivity) h1 D_tot
          _ = (6 : ℝ) ^ D_tot * ‖s‖ ^ D_tot := mul_pow 6 ‖s‖ D_tot
      calc
        ‖H_plus s‖ ≤ C_half * (1 + ‖s‖) ^ D_tot := hH_plus_bound s hre
        _ ≤ C_half * ((6 : ℝ) ^ D_tot * ‖s‖ ^ D_tot) :=
          mul_le_mul_of_nonneg_left h2 hC_half_pos.le
        _ = (C_half * (6 : ℝ) ^ D_tot) * ‖s‖ ^ D_tot := by ring
    · have hle : s.re ≤ 1 := le_of_not_ge hre
      rw [hH_left s hle, norm_neg, RingHomIsometric.norm_map]
      have hrefl_re : 1 ≤ (reflectOne s).re := by
        rw [reflectOne_re]
        linarith
      have hrefl_norm : 1 + ‖reflectOne s‖ ≤ 6 * ‖s‖ := by
        have hn : ‖reflectOne s‖ ≤ 2 + ‖s‖ := by
          unfold reflectOne
          calc
            ‖(2 : ℂ) - starRingEnd ℂ s‖ ≤ ‖(2 : ℂ)‖ + ‖starRingEnd ℂ s‖ := norm_sub_le _ _
            _ = 2 + ‖s‖ := by rw [RingHomIsometric.norm_map]; norm_num
        linarith
      have h2 : (1 + ‖reflectOne s‖) ^ D_tot ≤ (6 : ℝ) ^ D_tot * ‖s‖ ^ D_tot := by
        calc
          (1 + ‖reflectOne s‖) ^ D_tot ≤ (6 * ‖s‖) ^ D_tot :=
            pow_le_pow_left₀ (by positivity) hrefl_norm D_tot
          _ = (6 : ℝ) ^ D_tot * ‖s‖ ^ D_tot := mul_pow 6 ‖s‖ D_tot
      calc
        ‖H_plus (reflectOne s)‖ ≤ C_half * (1 + ‖reflectOne s‖) ^ D_tot :=
          hH_plus_bound (reflectOne s) hrefl_re
        _ ≤ C_half * ((6 : ℝ) ^ D_tot * ‖s‖ ^ D_tot) :=
          mul_le_mul_of_nonneg_left h2 hC_half_pos.le
        _ = (C_half * (6 : ℝ) ^ D_tot) * ‖s‖ ^ D_tot := by ring
  obtain ⟨Q, _, hQ_eq⟩ := hH_entire.exists_polynomial_of_isBigO hH_bigO
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := A₁.coeff_bound
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := A₂.coeff_bound
  let W₁ : ℝ := ∑' pk, kernelMajorant M₁ pk
  let W₂ : ℝ := ∑' pk, kernelMajorant M₂ pk
  have hW₁_nonneg : 0 ≤ W₁ := tsum_nonneg (kernelMajorant_nonneg hM₁_nonneg)
  have hW₂_nonneg : 0 ≤ W₂ := tsum_nonneg (kernelMajorant_nonneg hM₂_nonneg)
  have hreg_diff_decay : ∀ s : ℂ, 2 ≤ s.re →
      ‖A₁.regKernel s - A₂.regKernel s‖ ≤ (W₁ + W₂) * (2 : ℝ) ^ (-(s.re - 2)) := by
    intro s hs2
    have hs_gt : 1 < s.re := by linarith
    have hs₁ : HasSum (kernelDirichletTerm A₁ s)
        (A₁.regKernel s + A₁.overlapResidue / (s - 1) ^ 2) := A₁.dirichlet_eq s hs_gt
    have hs₂ : HasSum (kernelDirichletTerm A₂ s)
        (A₂.regKernel s + A₂.overlapResidue / (s - 1) ^ 2) := A₂.dirichlet_eq s hs_gt
    have hdiff_eq : A₁.regKernel s - A₂.regKernel s =
        (∑' pk, kernelDirichletTerm A₁ s pk) - (∑' pk, kernelDirichletTerm A₂ s pk) := by
      rw [hs₁.tsum_eq, hs₂.tsum_eq, h_res]
      ring
    have hbd1 : ‖∑' pk, kernelDirichletTerm A₁ s pk‖ ≤ W₁ * (2 : ℝ) ^ (-(s.re - 2)) := by
      have h1 := norm_tsum_le_tsum_norm (summable_norm_kernelDirichletTerm A₁ hM₁_nonneg hM₁ hs2)
      have h2 : (∑' pk, ‖kernelDirichletTerm A₁ s pk‖) ≤
          ∑' pk, kernelMajorant M₁ pk * (2 : ℝ) ^ (-(s.re - 2)) :=
        Summable.tsum_le_tsum
          (fun pk => norm_kernelDirichletTerm_le A₁ hM₁_nonneg hM₁ hs2 (by decide : 1 ≤ 2)
            (fun ⟨hp, _, hk⟩ => le_trans hp.two_le (Nat.le_self_pow (by omega : pk.2 ≠ 0) pk.1)))
          (summable_norm_kernelDirichletTerm A₁ hM₁_nonneg hM₁ hs2)
          ((summable_kernelMajorant hM₁_nonneg).mul_right _)
      rw [tsum_mul_right] at h2
      exact h1.trans h2
    have hbd2 : ‖∑' pk, kernelDirichletTerm A₂ s pk‖ ≤ W₂ * (2 : ℝ) ^ (-(s.re - 2)) := by
      have h1 := norm_tsum_le_tsum_norm (summable_norm_kernelDirichletTerm A₂ hM₂_nonneg hM₂ hs2)
      have h2 : (∑' pk, ‖kernelDirichletTerm A₂ s pk‖) ≤
          ∑' pk, kernelMajorant M₂ pk * (2 : ℝ) ^ (-(s.re - 2)) :=
        Summable.tsum_le_tsum
          (fun pk => norm_kernelDirichletTerm_le A₂ hM₂_nonneg hM₂ hs2 (by decide : 1 ≤ 2)
            (fun ⟨hp, _, hk⟩ => le_trans hp.two_le (Nat.le_self_pow (by omega : pk.2 ≠ 0) pk.1)))
          (summable_norm_kernelDirichletTerm A₂ hM₂_nonneg hM₂ hs2)
          ((summable_kernelMajorant hM₂_nonneg).mul_right _)
      rw [tsum_mul_right] at h2
      exact h1.trans h2
    rw [hdiff_eq]
    calc
      ‖(∑' pk, kernelDirichletTerm A₁ s pk) - (∑' pk, kernelDirichletTerm A₂ s pk)‖
          ≤ ‖∑' pk, kernelDirichletTerm A₁ s pk‖ + ‖∑' pk, kernelDirichletTerm A₂ s pk‖ :=
            norm_sub_le _ _
      _ ≤ W₁ * (2 : ℝ) ^ (-(s.re - 2)) + W₂ * (2 : ℝ) ^ (-(s.re - 2)) := add_le_add hbd1 hbd2
      _ = (W₁ + W₂) * (2 : ℝ) ^ (-(s.re - 2)) := by ring
  have hQ_zero : Q = 0 := by
    refine poly_eq_zero_of_nat_shift_decay Q (C := CB₁ * CB₂ * (W₁ + W₂)) (D := D₁ + D₂)
      (by positivity) (fun m => ?_)
    let s : ℂ := ((m + 2 : ℕ) : ℂ)
    have hs_re : s.re = ((m + 2 : ℕ) : ℝ) := by simp [s]
    have hs2 : 2 ≤ s.re := by
      rw [hs_re]
      exact_mod_cast (by omega : 2 ≤ m + 2)
    have hs1 : 1 ≤ s.re := by linarith
    have hsU : s ∈ U := hU_sub hs1
    have hne1 : ∀ t ∈ A₁.shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ) := by
      intro t _ heq
      have hre := congrArg Complex.re heq
      simp [hs_re] at hre
      linarith
    have hne2 : ∀ t ∈ A₂.shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ) := by
      intro t _ heq
      have hre := congrArg Complex.re heq
      simp [hs_re] at hre
      linarith
    have hQ_val : Q.eval s = B₁ s * B₂ s * (A₁.regKernel s - A₂.regKernel s) := by
      rw [← hQ_eq s, hH_right s hs1]
      dsimp [H_plus, B₁, B₂]
      rw [A₁.cleared_eq s hsU.1 hne1, A₂.cleared_eq s hsU.2 hne2]
      ring
    change ‖Q.eval s‖ ≤ _
    rw [hQ_val, norm_mul, norm_mul]
    have hsnorm : ‖s‖ = ((m + 2 : ℕ) : ℝ) := Complex.norm_natCast (m + 2)
    have hB_prod : ‖B₁ s‖ * ‖B₂ s‖ ≤ (CB₁ * CB₂) * (1 + ((m + 2 : ℕ) : ℝ)) ^ (D₁ + D₂) := by
      rw [← hsnorm, pow_add]
      calc
        ‖B₁ s‖ * ‖B₂ s‖ ≤ (CB₁ * (1 + ‖s‖) ^ D₁) * (CB₂ * (1 + ‖s‖) ^ D₂) :=
          mul_le_mul (hCB₁ s) (hCB₂ s) (norm_nonneg _) (by positivity)
        _ = (CB₁ * CB₂) * ((1 + ‖s‖) ^ D₁ * (1 + ‖s‖) ^ D₂) := by ring
    have hreg := hreg_diff_decay s hs2
    have hre_sub : -(s.re - 2) = -(m : ℝ) := by
      rw [hs_re]
      push_cast
      ring
    rw [hre_sub] at hreg
    calc
      ‖B₁ s‖ * ‖B₂ s‖ * ‖A₁.regKernel s - A₂.regKernel s‖
          ≤ ((CB₁ * CB₂) * (1 + ((m + 2 : ℕ) : ℝ)) ^ (D₁ + D₂)) *
              ((W₁ + W₂) * (2 : ℝ) ^ (-(m : ℝ))) :=
            mul_le_mul hB_prod hreg (norm_nonneg _) (by positivity)
      _ = (CB₁ * CB₂ * (W₁ + W₂)) * (1 + ((m + 2 : ℕ) : ℝ)) ^ (D₁ + D₂) *
            (2 : ℝ) ^ (-(m : ℝ)) := by ring
  have hreg_eq_ge_two : ∀ s : ℂ, 2 ≤ s.re → A₁.regKernel s = A₂.regKernel s := by
    intro s hs2
    have hs1 : 1 ≤ s.re := by linarith
    have hs_ne1 : s.re ≠ 1 := by linarith
    have hsU : s ∈ U := hU_sub hs1
    have hne1 : ∀ t ∈ A₁.shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ) := by
      intro t _ heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
    have hne2 : ∀ t ∈ A₂.shiftedPoles, s ≠ 1 + Complex.I * (t : ℂ) := by
      intro t _ heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
    have h0 : B₁ s * B₂ s * (A₁.regKernel s - A₂.regKernel s) = 0 := by
      have h1 : H_all s = 0 := by rw [hQ_eq s, hQ_zero]; simp
      rw [hH_right s hs1] at h1
      dsimp [H_plus, B₁, B₂] at h1
      rw [A₁.cleared_eq s hsU.1 hne1, A₂.cleared_eq s hsU.2 hne2] at h1
      linear_combination h1
    have hB₁_ne : B₁ s ≠ 0 :=
      boundaryClearPoly_ne_zero_of_re_ne_one A₁.shiftedPoles A₁.shiftedPoleOrder hs_ne1
    have hB₂_ne : B₂ s ≠ 0 :=
      boundaryClearPoly_ne_zero_of_re_ne_one A₂.shiftedPoles A₂.shiftedPoleOrder hs_ne1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hB₁_ne hB₂_ne))
  by_contra hnot_all
  push Not at hnot_all
  rcases hnot_all with ⟨p₀, k₀, hp₀, hnot₀, hk₀, hneq₀⟩
  let P : ℕ → Prop := fun N =>
    ∃ p k : ℕ, Nat.Prime p ∧ p ∉ A₁.omitted ∧ 1 ≤ k ∧ p ^ k = N ∧
      A₁.groupedCoeff p k ≠ A₂.groupedCoeff p k
  have hexP : ∃ N : ℕ, P N := ⟨p₀ ^ k₀, p₀, k₀, hp₀, hnot₀, hk₀, rfl, hneq₀⟩
  let N₀ : ℕ := Nat.find hexP
  obtain ⟨p₁, k₁, hp₁, hnot₁, hk₁, hpk₁, hneq₁⟩ := Nat.find_spec hexP
  change p₁ ^ k₁ = N₀ at hpk₁
  have hN₀_ge_two : 2 ≤ N₀ := by
    rw [← hpk₁]
    exact le_trans hp₁.two_le (Nat.le_self_pow (by omega : k₁ ≠ 0) p₁)
  let c₀ : ℂ := ((Real.log p₁ : ℂ) ^ 2) * (A₁.groupedCoeff p₁ k₁ - A₂.groupedCoeff p₁ k₁) *
    (starRingEnd ℂ (A₁.probeChar p₁)) ^ k₁
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp [c₀]
    refine mul_ne_zero (mul_ne_zero ?_ (sub_ne_zero.mpr hneq₁)) ?_
    · refine pow_ne_zero 2 ?_
      exact_mod_cast (Real.log_pos (by exact_mod_cast hp₁.one_lt)).ne'
    · refine pow_ne_zero k₁ ?_
      exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr
        (h_probe_ne p₁ hp₁ hnot₁)
  have hlead_pos : 0 < ‖c₀‖ * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ :=
    mul_pos (norm_pos_iff.mpr hc₀_ne) (inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) 2))
  have hbound_each : ∀ m : ℕ,
      ‖c₀‖ * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ ≤
        (W₁ + W₂) * ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ m := by
    intro m
    let s : ℂ := ((m + 2 : ℕ) : ℂ)
    have hs_re : s.re = ((m + 2 : ℕ) : ℝ) := by simp [s]
    have hs2 : 2 ≤ s.re := by
      rw [hs_re]
      exact_mod_cast (by omega : 2 ≤ m + 2)
    have hs_gt : 1 < s.re := by linarith
    have hs₁ : HasSum (kernelDirichletTerm A₁ s)
        (A₁.regKernel s + A₁.overlapResidue / (s - 1) ^ 2) := A₁.dirichlet_eq s hs_gt
    have hs₂ : HasSum (kernelDirichletTerm A₂ s)
        (A₂.regKernel s + A₂.overlapResidue / (s - 1) ^ 2) := A₂.dirichlet_eq s hs_gt
    let Δ : ℕ × ℕ → ℂ := fun pk => kernelDirichletTerm A₁ s pk - kernelDirichletTerm A₂ s pk
    have hΔ_sum : HasSum Δ 0 := by
      have hsub := hs₁.sub hs₂
      rw [hreg_eq_ge_two s hs2, h_res, sub_self] at hsub
      exact hsub
    have hΔ_norm_sum : Summable (fun pk => ‖Δ pk‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun pk => norm_sub_le (kernelDirichletTerm A₁ s pk) (kernelDirichletTerm A₂ s pk)) ?_
      exact (summable_norm_kernelDirichletTerm A₁ hM₁_nonneg hM₁ hs2).add
        (summable_norm_kernelDirichletTerm A₂ hM₂_nonneg hM₂ hs2)
    let tail : ℕ × ℕ → ℂ := fun pk => if pk = (p₁, k₁) then 0 else Δ pk
    have hsingle : HasSum (fun pk : ℕ × ℕ => if pk = (p₁, k₁) then Δ (p₁, k₁) else 0)
        (Δ (p₁, k₁)) := hasSum_ite_eq (p₁, k₁) (Δ (p₁, k₁))
    have htail_sum : HasSum tail (-Δ (p₁, k₁)) := by
      have hsub := hΔ_sum.sub hsingle
      rw [zero_sub] at hsub
      refine hsub.congr_fun fun pk => ?_
      dsimp [tail]
      by_cases hpk : pk = (p₁, k₁)
      · subst hpk; simp
      · simp [hpk]
    have htail_norm_sum : Summable (fun pk => ‖tail pk‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun pk => ?_) hΔ_norm_sum
      dsimp [tail]
      split_ifs
      · simp
      · exact le_rfl
    have htail_term_le : ∀ pk : ℕ × ℕ,
        ‖tail pk‖ ≤ (kernelMajorant M₁ pk + kernelMajorant M₂ pk) *
          ((N₀ + 1 : ℕ) : ℝ) ^ (-(m : ℝ)) := by
      intro pk
      dsimp [tail]
      by_cases hpk : pk = (p₁, k₁)
      · rw [ite_eq_left hpk, norm_zero]
        exact mul_nonneg (add_nonneg (kernelMajorant_nonneg hM₁_nonneg pk)
          (kernelMajorant_nonneg hM₂_nonneg pk)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · rw [ite_eq_right hpk]
        by_cases hc : Nat.Prime pk.1 ∧ pk.1 ∉ A₁.omitted ∧ 1 ≤ pk.2
        · by_cases hlt : pk.1 ^ pk.2 < N₀
          · have hnotP : ¬ P (pk.1 ^ pk.2) := Nat.find_min hexP hlt
            have hce : A₁.groupedCoeff pk.1 pk.2 = A₂.groupedCoeff pk.1 pk.2 := by
              by_contra hne_c
              exact hnotP ⟨pk.1, pk.2, hc.1, hc.2.1, hc.2.2, rfl, hne_c⟩
            have hΔ0 : Δ pk = 0 := by
              dsimp [Δ, kernelDirichletTerm]
              rw [← h_omitted, ← h_probe_eq, ite_eq_left hc, ite_eq_left hc, hce, sub_self]
            rw [hΔ0, norm_zero]
            exact mul_nonneg (add_nonneg (kernelMajorant_nonneg hM₁_nonneg pk)
              (kernelMajorant_nonneg hM₂_nonneg pk)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          · have hge : N₀ ≤ pk.1 ^ pk.2 := le_of_not_gt hlt
            have hne_pow : pk.1 ^ pk.2 ≠ N₀ := by
              intro heq_pow
              rw [← hpk₁] at heq_pow
              exact hpk (prime_pow_inj_pair hc.1 hc.2.2 hp₁ hk₁ heq_pow)
            have hge_succ : N₀ + 1 ≤ pk.1 ^ pk.2 := by omega
            have hre_sub : -(s.re - 2) = -(m : ℝ) := by
              rw [hs_re]
              push_cast
              ring
            have hb₁ := norm_kernelDirichletTerm_le A₁ hM₁_nonneg hM₁ hs2
              (N := N₀ + 1) (by omega) (fun _ => hge_succ)
            have hb₂ := norm_kernelDirichletTerm_le A₂ hM₂_nonneg hM₂ hs2
              (N := N₀ + 1) (by omega) (fun _ => hge_succ)
            rw [hre_sub] at hb₁ hb₂
            calc
              ‖Δ pk‖ ≤ ‖kernelDirichletTerm A₁ s pk‖ + ‖kernelDirichletTerm A₂ s pk‖ :=
                norm_sub_le _ _
              _ ≤ kernelMajorant M₁ pk * ((N₀ + 1 : ℕ) : ℝ) ^ (-(m : ℝ)) +
                    kernelMajorant M₂ pk * ((N₀ + 1 : ℕ) : ℝ) ^ (-(m : ℝ)) := add_le_add hb₁ hb₂
              _ = (kernelMajorant M₁ pk + kernelMajorant M₂ pk) *
                    ((N₀ + 1 : ℕ) : ℝ) ^ (-(m : ℝ)) := by ring
        · have hc₂ : ¬(Nat.Prime pk.1 ∧ pk.1 ∉ A₂.omitted ∧ 1 ≤ pk.2) := by
            rwa [← h_omitted]
          have hΔ0 : Δ pk = 0 := by
            dsimp [Δ, kernelDirichletTerm]
            rw [ite_eq_right hc, ite_eq_right hc₂, sub_zero]
          rw [hΔ0, norm_zero]
          exact mul_nonneg (add_nonneg (kernelMajorant_nonneg hM₁_nonneg pk)
            (kernelMajorant_nonneg hM₂_nonneg pk)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hΔ_head_norm : ‖Δ (p₁, k₁)‖ =
        ‖c₀‖ * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ * ((N₀ : ℝ) ^ m)⁻¹ := by
      have hc₁ : Nat.Prime p₁ ∧ p₁ ∉ A₁.omitted ∧ 1 ≤ k₁ := ⟨hp₁, hnot₁, hk₁⟩
      have hc₂ : Nat.Prime p₁ ∧ p₁ ∉ A₂.omitted ∧ 1 ≤ k₁ := by rwa [← h_omitted]
      have hΔ_val : Δ (p₁, k₁) = c₀ * ((p₁ : ℂ) ^ (-(k₁ : ℂ) * s)) := by
        dsimp [Δ, kernelDirichletTerm, c₀]
        rw [ite_eq_left hc₁, ite_eq_left hc₂, ← h_probe_eq]
        ring
      rw [hΔ_val, norm_mul]
      have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
      have hcast_p₁ : (p₁ : ℂ) = ((p₁ : ℝ) : ℂ) := rfl
      rw [hcast_p₁, Complex.norm_cpow_eq_rpow_re_of_pos hp₁_pos]
      have hN₀_eq : (N₀ : ℝ) = (p₁ : ℝ) ^ (k₁ : ℝ) := by
        rw [← hpk₁, Nat.cast_pow, Real.rpow_natCast]
      have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by positivity
      have hre_eq : (-(k₁ : ℂ) * s).re = (k₁ : ℝ) * ((-2 : ℝ) + (-(m : ℝ))) := by
        simp [hs_re]
        ring
      rw [hre_eq, Real.rpow_mul hp₁_pos.le, ← hN₀_eq, Real.rpow_add hN₀_pos,
        Real.rpow_neg hN₀_pos.le, Real.rpow_neg hN₀_pos.le, Real.rpow_natCast]
      ring
    have hhead_le_tail : ‖Δ (p₁, k₁)‖ ≤
        (W₁ + W₂) * (((N₀ + 1 : ℕ) : ℝ) ^ m)⁻¹ := by
      have heq_norm : ‖Δ (p₁, k₁)‖ = ‖∑' pk, tail pk‖ := by
        rw [htail_sum.tsum_eq, norm_neg]
      rw [heq_norm]
      have h1 := norm_tsum_le_tsum_norm htail_norm_sum
      have h2 : (∑' pk, ‖tail pk‖) ≤
          ∑' pk, (kernelMajorant M₁ pk + kernelMajorant M₂ pk) *
            ((N₀ + 1 : ℕ) : ℝ) ^ (-(m : ℝ)) :=
        Summable.tsum_le_tsum htail_term_le htail_norm_sum
          (((summable_kernelMajorant hM₁_nonneg).add
            (summable_kernelMajorant hM₂_nonneg)).mul_right _)
      rw [tsum_mul_right, Summable.tsum_add (summable_kernelMajorant hM₁_nonneg)
        (summable_kernelMajorant hM₂_nonneg),
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast] at h2
      exact h1.trans h2
    rw [hΔ_head_norm] at hhead_le_tail
    have hN₀_pow_pos : (0 : ℝ) < (N₀ : ℝ) ^ m := pow_pos (by positivity) m
    have hmul := mul_le_mul_of_nonneg_right hhead_le_tail hN₀_pow_pos.le
    have hlhs : ‖c₀‖ * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ * ((N₀ : ℝ) ^ m)⁻¹ * (N₀ : ℝ) ^ m =
        ‖c₀‖ * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hN₀_pow_pos.ne', mul_one]
    have hrhs : (W₁ + W₂) * (((N₀ + 1 : ℕ) : ℝ) ^ m)⁻¹ * (N₀ : ℝ) ^ m =
        (W₁ + W₂) * ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ m := by
      rw [div_pow, div_eq_inv_mul, mul_assoc]
    rwa [hlhs, hrhs] at hmul
  have hratio_abs : |(N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)| < 1 := by
    have hden_pos : (0 : ℝ) < ((N₀ + 1 : ℕ) : ℝ) := by positivity
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg N₀) hden_pos.le), div_lt_one hden_pos]
    exact_mod_cast Nat.lt_succ_self N₀
  have hlim_rhs : Tendsto (fun m : ℕ => (W₁ + W₂) * ((N₀ : ℝ) / ((N₀ + 1 : ℕ) : ℝ)) ^ m)
      atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hratio_abs
    simpa using h0.const_mul (W₁ + W₂)
  have hle_zero : ‖c₀‖ * ((N₀ : ℝ) ^ (2 : ℝ))⁻¹ ≤ 0 :=
    ge_of_tendsto' hlim_rhs hbound_each
  linarith

/-- **Headline Theorem 1 (`single_probe_oriented_satake_injectivity_proof`)**:
For any number field `E`, any ranks `m₁, m₂ ≥ 0`, any unramified Satake parameter families
`π₁, π₂` over `E`, any single nonvanishing probe character, and any `δ > 0`, equality of the
leading overlap residue and of Ye's `(7.21)` secondary pair-correlation functional across all
admissible smooth real-test pairs supported in `(-δ, δ)` (even allowing arbitrary finite sets of
shifted boundary poles on `Re(s) = 1 \ {1}`) uniquely determines the formally induced Satake
polynomial `P_{π, p}(X)` at every prime `p ∉ omitted`. -/
theorem single_probe_oriented_satake_injectivity_proof
    {E : Type*} [Field E] [NumberField E] {m₁ m₂ : ℕ}
    (π₁ : GlobalSatakeFamily E m₁) (π₂ : GlobalSatakeFamily E m₂)
    (A₁ A₂ : PairCorrelationKernel)
    {δ : ℝ} (hδ : 0 < δ)
    (h_omitted : A₁.omitted = A₂.omitted)
    (h_bad₁ : π₁.badPrimes ⊆ A₁.omitted)
    (h_bad₂ : π₂.badPrimes ⊆ A₂.omitted)
    (h_coeff₁ : ∀ p k : ℕ, Nat.Prime p → p ∉ A₁.omitted → 1 ≤ k →
      A₁.groupedCoeff p k = groupedSatakeTrace π₁ p k)
    (h_coeff₂ : ∀ p k : ℕ, Nat.Prime p → p ∉ A₂.omitted → 1 ≤ k →
      A₂.groupedCoeff p k = groupedSatakeTrace π₂ p k)
    (h_probe_eq : A₁.probeChar = A₂.probeChar)
    (h_probe_ne : ∀ p : ℕ, Nat.Prime p → p ∉ A₁.omitted → A₁.probeChar p ≠ 0)
    (h_res : A₁.overlapResidue = A₂.overlapResidue)
    (h_ye : ∀ (fHat gHat : ℝ → ℂ) (J : ℕ),
      IsAdmissibleRealTest δ fHat → IsAdmissibleRealTest δ gHat →
        yeSecondaryFunctional (fun j => A₁.secondaryConst j) fHat gHat J =
          yeSecondaryFunctional (fun j => A₂.secondaryConst j) fHat gHat J) :
    ∀ p : ℕ, Nat.Prime p → p ∉ A₁.omitted →
      inducedSatakePoly π₁ p = inducedSatakePoly π₂ p := by
  obtain ⟨heven, hodd⟩ := extract_secondary_constants_from_yeFunctional hδ h_ye
  have hcoeff := groupedCoeff_eq_of_secondaryConst_re_im_eq A₁ A₂ h_omitted h_probe_eq
    h_probe_ne h_res heven hodd
  intro p hp hnot₁
  have hnot₂ : p ∉ A₂.omitted := h_omitted ▸ hnot₁
  have hp_bad₁ : p ∉ π₁.badPrimes := fun hm => hnot₁ (h_bad₁ hm)
  have hp_bad₂ : p ∉ π₂.badPrimes := fun hm => hnot₂ (h_bad₂ hm)
  refine inducedSatakePoly_eq_of_groupedSatakeTrace_eq π₁ π₂ hp hp_bad₁ hp_bad₂ (fun k hk => ?_)
  rw [← h_coeff₁ p k hp hnot₁ hk, ← h_coeff₂ p k hp hnot₂ hk]
  exact hcoeff p k hp hnot₁ hk

end TruthMines.FunctorialityProbeInjectivity
