module

public import TruthMines.WeakCosmicCensorship.TrappedSurfaceBarrier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global hyperbolicity, past-inextendible causal reachability, and wave-gauge Cauchy uniqueness

This module closes the domain-of-dependence and geometric uniqueness link between the compressed
flat-Kasner core ball `B(0, (126 / 125) r₀)` of our globally asymptotically flat 3D Einstein vacuum
initial data `(g₀, k₀)` and any 4D Lorentzian Einstein vacuum development of `(g₀, k₀)`:

1. **Exact future causal domain of dependence `kasnerFutureDoD4 r₀` and past-inextendible causal
   curve reachability (`past_inextendible_slab_reaches_initial_ball_kasnerDoD4`,
   `past_inextendible_pos_tends_to_initial_ball_kasnerDoD4`)**:
   Using the sharp two-time anisotropic 3D Kasner light-cone eikonal inequality
   `‖x(b) - x(a)‖ ≤ r₀ (u(t(a)) - u(t(b)))`, we prove that the explicit region
   `kasnerFutureDoD4 r₀ = {p | 0 ≤ p 0 < r₀ / 3 ∧ ‖spatialPart4 p‖ + r₀ (1 - u(p 0)) < (126/125) r₀}`
   (which strictly contains the entire collapse cylinder `[0, r₀ / 3) × B(0, (1 / 125) r₀)` and
   every dynamically formed trapped `2`-ellipsoid) is backward-causally invariant and that *every*
   past-inextendible differentiable causal curve starting in `kasnerFutureDoD4 r₀` reaches the
   initial Cauchy ball `{0} × B(0, (126 / 125) r₀)`.
2. **Closed-form wave-coordinate Kasner spacetime `kasnerWaveMetric4 c r₀` and Choquet-Bruhat
   nonlinear 4D wave-gauge Cauchy uniqueness (`einstein_vacuum_wave_gauge_uniqueness_kasnerDoD4`)**:
   Reparameterizing time by `t(τ) = (r₀ / 3) (1 - exp(-3 τ / r₀))` (`τ ∈ [0, ∞) ↔ t ∈ [0, r₀ / 3)`)
   places `kasnerMetric4 c (r₀ / 3)` in exact global harmonic/wave coordinates
   (`harmonicGaugeVec4 = 0`). Combining the 4D Harmonic Ricci Identity with a weighted 1D-iterated
   causal-cone energy estimate and Grönwall's inequality proves from first principles that *any*
   `C²` 4D Lorentzian Einstein vacuum metric `G` in wave coordinates inducing `(g₀, k₀)` on
   `B(0, (126 / 125) r₀)` coincides identically with `kasnerWaveMetric4 c r₀` across the entire
   wave-coordinate causal domain of dependence `kasnerWaveFutureDoD4 r₀`, transferring the
   dynamically formed compact embedded trapped `2`-ellipsoids and finite-proper-time Kretschmann
   blowup isometrically into any wave-coordinate vacuum development of the full initial data.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Metric Set
open TruthMines.VacuumTrappedSurfaces
open scoped ContDiff Real Topology

namespace TruthMines.WeakCosmicCensorship

/-! ### 1. Future causal domain of dependence `kasnerFutureDoD4` and past-inextendible reachability -/

/-- Exact future causal domain of dependence of `{0} × B(0, (126 / 125) r₀)` inside `kasnerSlab4 (r₀ / 3)`:
`kasnerFutureDoD4 r₀ = {p | 0 ≤ p 0 ∧ p 0 < r₀ / 3 ∧ ‖spatialPart4 p‖ + r₀ (1 - u(p 0)) < (126 / 125) r₀}`. -/
def kasnerFutureDoD4 (r₀ : ℝ) : Set SpacetimePt4 :=
  {p : SpacetimePt4 |
    0 ≤ p 0 ∧ p 0 < r₀ / 3 ∧
    ‖spatialPart4 p‖ + r₀ * (1 - kasnerScale (r₀ / 3) (p 0)) < (126 / 125 : ℝ) * r₀}

lemma kasnerFutureDoD4_subset_slab (r₀ : ℝ) :
    kasnerFutureDoD4 r₀ ⊆ kasnerSlab4 (r₀ / 3) :=
  fun _ hp => hp.2.1

lemma mkSpacetimePt4_zero_mem_kasnerFutureDoD4 {r₀ : ℝ} (hr₀ : 0 < r₀) (x : Vec3) :
    mkSpacetimePt4 0 x ∈ kasnerFutureDoD4 r₀ ↔
      x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀) := by
  have hT : 0 < r₀ / 3 := by linarith
  have hsc0 : kasnerScale (r₀ / 3) 0 = 1 := by
    unfold kasnerScale
    rw [sub_zero, div_self (ne_of_gt hT), Real.one_rpow]
  simp [kasnerFutureDoD4, hT, hsc0, Metric.mem_ball, dist_zero_right]

lemma cylinder_subset_kasnerFutureDoD4 {r₀ t : ℝ} (hr₀ : 0 < r₀)
    (ht0 : 0 ≤ t) (htT : t < r₀ / 3) {x : Vec3}
    (hx : x ∈ Metric.ball (0 : Vec3) ((1 / 125 : ℝ) * r₀)) :
    mkSpacetimePt4 t x ∈ kasnerFutureDoD4 r₀ := by
  have hT : 0 < r₀ / 3 := by linarith
  have hu_pos : 0 < kasnerScale (r₀ / 3) t := kasnerScale_pos hT htT
  rw [Metric.mem_ball, dist_zero_right] at hx
  refine ⟨ht0, htT, ?_⟩
  simp only [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
  nlinarith

/-- Two-time sharp spatial displacement and backward eikonal monotonicity along any past-directed
differentiable causal curve `η` in `kasnerMetric4 c (r₀ / 3)`. -/
theorem past_causal_displacement_kasner_two_time
    {c r₀ s₁ s₂ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hs : s₁ ≤ s₂)
    {η : ℝ → SpacetimePt4}
    (hdiff : ∀ μ : Fin 4, ∀ s ∈ Icc s₁ s₂, DifferentiableAt ℝ (fun τ => η τ μ) s)
    (hs₁T : η s₁ 0 < r₀ / 3) (hs₂0 : 0 ≤ η s₂ 0)
    (hpast : ∀ s ∈ Icc s₁ s₂, deriv (fun τ => η τ 0) s ≤ 0)
    (hcausal : ∀ s ∈ Icc s₁ s₂,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c (r₀ / 3) (η s) α β *
          deriv (fun τ => η τ α) s * deriv (fun τ => η τ β) s ≤ 0) :
    ‖spatialPart4 (η s₁) - spatialPart4 (η s₂)‖ ≤
      r₀ * (kasnerScale (r₀ / 3) (η s₂ 0) - kasnerScale (r₀ / 3) (η s₁ 0)) ∧
    ‖spatialPart4 (η s₂)‖ + r₀ * (1 - kasnerScale (r₀ / 3) (η s₂ 0)) ≤
      ‖spatialPart4 (η s₁)‖ + r₀ * (1 - kasnerScale (r₀ / 3) (η s₁ 0)) := by
  let γ : ℝ → SpacetimePt4 := fun τ => η (s₁ + s₂ - τ)
  have hmem_rev : ∀ s ∈ Icc s₁ s₂, s₁ + s₂ - s ∈ Icc s₁ s₂ := by
    intro s hsm; exact ⟨by linarith [hsm.2], by linarith [hsm.1]⟩
  have hderiv_rev : ∀ μ : Fin 4, ∀ s ∈ Icc s₁ s₂,
      HasDerivAt (fun τ => γ τ μ) (-deriv (fun τ => η τ μ) (s₁ + s₂ - s)) s := by
    intro μ s hsm
    have hd_in : HasDerivAt (fun τ : ℝ => s₁ + s₂ - τ) (-1 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_sub (s₁ + s₂)
    have hd_out := (hdiff μ (s₁ + s₂ - s) (hmem_rev s hsm)).hasDerivAt
    simpa [γ, Function.comp_def, mul_comm] using hd_out.comp s hd_in
  have hγ_a : γ s₁ = η s₂ := by dsimp [γ]; ring_nf
  have hγ_b : γ s₂ = η s₁ := by dsimp [γ]; ring_nf
  have h2 := causal_domainOfDependence_kasner_two_time hc hr₀ hs
    (γ := γ)
    (fun μ s hsm => (hderiv_rev μ s hsm).differentiableAt)
    (by rw [hγ_a]; exact hs₂0)
    (by rw [hγ_b]; exact hs₁T)
    (fun s hsm => by
      rw [(hderiv_rev 0 s hsm).deriv]
      linarith [hpast (s₁ + s₂ - s) (hmem_rev s hsm)])
    (fun s hsm => by
      have hq := hcausal (s₁ + s₂ - s) (hmem_rev s hsm)
      have heq : (∑ α : Fin 4, ∑ β : Fin 4,
          kasnerMetric4 c (r₀ / 3) (γ s) α β *
            deriv (fun τ => γ τ α) s * deriv (fun τ => γ τ β) s) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            kasnerMetric4 c (r₀ / 3) (η (s₁ + s₂ - s)) α β *
              deriv (fun τ => η τ α) (s₁ + s₂ - s) *
              deriv (fun τ => η τ β) (s₁ + s₂ - s) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [(hderiv_rev α s hsm).deriv, (hderiv_rev β s hsm).deriv]
        dsimp [γ]; ring
      rw [heq]; exact hq)
  rw [hγ_a, hγ_b] at h2
  refine ⟨h2, ?_⟩
  have htri : ‖spatialPart4 (η s₂)‖ ≤
      ‖spatialPart4 (η s₁)‖ + ‖spatialPart4 (η s₁) - spatialPart4 (η s₂)‖ := by
    calc ‖spatialPart4 (η s₂)‖
        = ‖spatialPart4 (η s₁) - (spatialPart4 (η s₁) - spatialPart4 (η s₂))‖ := by abel_nf
      _ ≤ ‖spatialPart4 (η s₁)‖ + ‖spatialPart4 (η s₁) - spatialPart4 (η s₂)‖ := norm_sub_le _ _
  linarith

private lemma eq_mkSpacetimePt4_self (p : SpacetimePt4) :
    mkSpacetimePt4 (p 0) (spatialPart4 p) = p := by
  ext μ
  fin_cases μ <;> simp [mkSpacetimePt4, spatialPart4]

/-- Every past-directed differentiable causal curve `η : [0, ∞) → ℝ^{1+3}` starting in
`kasnerFutureDoD4 r₀` that remains in `{0 ≤ p 0}` stays inside `kasnerFutureDoD4 r₀` for all
`s ≥ 0` and converges as `s → +∞` to a limit point `mkSpacetimePt4 tStar xStar ∈ kasnerFutureDoD4 r₀`. -/
theorem tendsto_of_past_causal_nonneg_kasnerDoD4
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {η : ℝ → SpacetimePt4}
    (h0_mem : η 0 ∈ kasnerFutureDoD4 r₀)
    (hdiff : ∀ μ : Fin 4, ∀ s ≥ 0, DifferentiableAt ℝ (fun τ => η τ μ) s)
    (hnonneg : ∀ s ≥ 0, 0 ≤ η s 0)
    (hpast : ∀ s ≥ 0, deriv (fun τ => η τ 0) s ≤ 0)
    (hcausal : ∀ s ≥ 0,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c (r₀ / 3) (η s) α β *
          deriv (fun τ => η τ α) s * deriv (fun τ => η τ β) s ≤ 0) :
    (∀ s ≥ 0, η s ∈ kasnerFutureDoD4 r₀) ∧
    ∃ (tStar : ℝ) (xStar : Vec3),
      mkSpacetimePt4 tStar xStar ∈ kasnerFutureDoD4 r₀ ∧
      Tendsto η atTop (𝓝 (mkSpacetimePt4 tStar xStar)) := by
  have hT : 0 < r₀ / 3 := by linarith
  have hanti0 : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ → η s₂ 0 ≤ η s₁ 0 := by
    intro s₁ s₂ hs₁ hs₁₂
    have hmono_neg : MonotoneOn (fun τ => -(η τ 0)) (Icc s₁ s₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
        (fun s hs => (hdiff 0 s (le_trans hs₁ hs.1)).continuousAt.neg.continuousWithinAt)
        (fun s hs =>
          (hdiff 0 s (le_trans hs₁ (interior_subset hs).1)).neg.differentiableWithinAt)
        ?_
      intro s hs
      have hs_nn : 0 ≤ s := le_trans hs₁ (interior_subset hs).1
      rw [deriv.fun_neg]
      linarith [hpast s hs_nn]
    have hle := hmono_neg ⟨le_rfl, hs₁₂⟩ ⟨hs₁₂, le_rfl⟩ hs₁₂
    linarith
  have ht_lt : ∀ s ≥ 0, η s 0 < r₀ / 3 := fun s hs =>
    lt_of_le_of_lt (hanti0 le_rfl hs) h0_mem.2.1
  have hstep : ∀ ⦃s₁ s₂ : ℝ⦄, 0 ≤ s₁ → s₁ ≤ s₂ →
      ‖spatialPart4 (η s₁) - spatialPart4 (η s₂)‖ ≤
        r₀ * (kasnerScale (r₀ / 3) (η s₂ 0) - kasnerScale (r₀ / 3) (η s₁ 0)) ∧
      ‖spatialPart4 (η s₂)‖ + r₀ * (1 - kasnerScale (r₀ / 3) (η s₂ 0)) ≤
        ‖spatialPart4 (η s₁)‖ + r₀ * (1 - kasnerScale (r₀ / 3) (η s₁ 0)) := by
    intro s₁ s₂ hs₁ hs₁₂
    exact past_causal_displacement_kasner_two_time hc hr₀ hs₁₂
      (fun μ s hsm => hdiff μ s (le_trans hs₁ hsm.1))
      (ht_lt s₁ hs₁) (hnonneg s₂ (le_trans hs₁ hs₁₂))
      (fun s hsm => hpast s (le_trans hs₁ hsm.1))
      (fun s hsm => hcausal s (le_trans hs₁ hsm.1))
  have hall_mem : ∀ s ≥ 0, η s ∈ kasnerFutureDoD4 r₀ := by
    intro s hs
    refine ⟨hnonneg s hs, ht_lt s hs, ?_⟩
    exact lt_of_le_of_lt (hstep le_rfl hs).2 h0_mem.2.2
  let S₀ : Set ℝ := (fun s : ℝ => η s 0) '' Ici (0 : ℝ)
  have hS₀_ne : S₀.Nonempty := ⟨η 0 0, 0, le_rfl, rfl⟩
  have hS₀_bdd : BddBelow S₀ := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hnonneg s hs
  let tStar : ℝ := sInf S₀
  have ht_star_nn : 0 ≤ tStar := le_csInf hS₀_ne (by rintro _ ⟨s, hs, rfl⟩; exact hnonneg s hs)
  have ht_star_le0 : tStar ≤ η 0 0 := csInf_le hS₀_bdd ⟨0, le_rfl, rfl⟩
  have ht_star_lt : tStar < r₀ / 3 := lt_of_le_of_lt ht_star_le0 h0_mem.2.1
  have htend0 : Tendsto (fun s : ℝ => η s 0) atTop (𝓝 tStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hs₀_lt⟩ := exists_lt_of_csInf_lt hS₀_ne (lt_add_of_pos_right tStar hε)
    refine ⟨s₀, fun s hs => ?_⟩
    have hlo : tStar ≤ η s 0 := csInf_le hS₀_bdd ⟨s, le_trans hs₀ hs, rfl⟩
    have hhi : η s 0 ≤ η s₀ 0 := hanti0 hs₀ hs
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have htend_u :
      Tendsto (fun s : ℝ => kasnerScale (r₀ / 3) (η s 0)) atTop
        (𝓝 (kasnerScale (r₀ / 3) tStar)) :=
    ((hasDerivAt_kasnerScale hT ht_star_lt).continuousAt.tendsto).comp htend0
  have hcauchy_x : Cauchy (Filter.map (fun s : ℝ => spatialPart4 (η s)) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    have hε' : 0 < ε / (3 * r₀) := div_pos hε (by positivity)
    rw [Metric.tendsto_atTop] at htend_u
    obtain ⟨N, hN⟩ := htend_u (ε / (3 * r₀)) hε'
    let N₀ : ℝ := max N 0
    refine ⟨(fun s : ℝ => spatialPart4 (η s)) '' Ici N₀,
      Filter.image_mem_map (Filter.mem_atTop N₀), ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hs₁0 : 0 ≤ s₁ := le_trans (le_max_right N 0) hs₁
    have hs₂0 : 0 ≤ s₂ := le_trans (le_max_right N 0) hs₂
    have hs₁N : N ≤ s₁ := le_trans (le_max_left N 0) hs₁
    have hs₂N : N ≤ s₂ := le_trans (le_max_left N 0) hs₂
    have hu₁ := hN s₁ hs₁N
    have hu₂ := hN s₂ hs₂N
    rw [Real.dist_eq] at hu₁ hu₂
    rcases le_total s₁ s₂ with h12 | h21
    · rw [dist_eq_norm]
      have hd := (hstep hs₁0 h12).1
      have hdiff_u : kasnerScale (r₀ / 3) (η s₂ 0) - kasnerScale (r₀ / 3) (η s₁ 0) <
          2 * (ε / (3 * r₀)) := by
        linarith [(abs_lt.mp hu₁).1, (abs_lt.mp hu₂).2]
      calc ‖spatialPart4 (η s₁) - spatialPart4 (η s₂)‖
          ≤ r₀ * (kasnerScale (r₀ / 3) (η s₂ 0) - kasnerScale (r₀ / 3) (η s₁ 0)) := hd
        _ < r₀ * (2 * (ε / (3 * r₀))) := mul_lt_mul_of_pos_left hdiff_u hr₀
        _ = (2 / 3 : ℝ) * ε := by field_simp [ne_of_gt hr₀]
        _ < ε := by linarith
    · rw [dist_comm, dist_eq_norm]
      have hd := (hstep hs₂0 h21).1
      have hdiff_u : kasnerScale (r₀ / 3) (η s₁ 0) - kasnerScale (r₀ / 3) (η s₂ 0) <
          2 * (ε / (3 * r₀)) := by
        linarith [(abs_lt.mp hu₂).1, (abs_lt.mp hu₁).2]
      calc ‖spatialPart4 (η s₂) - spatialPart4 (η s₁)‖
          ≤ r₀ * (kasnerScale (r₀ / 3) (η s₁ 0) - kasnerScale (r₀ / 3) (η s₂ 0)) := hd
        _ < r₀ * (2 * (ε / (3 * r₀))) := mul_lt_mul_of_pos_left hdiff_u hr₀
        _ = (2 / 3 : ℝ) * ε := by field_simp [ne_of_gt hr₀]
        _ < ε := by linarith
  obtain ⟨xStar, hxStar⟩ := CompleteSpace.complete hcauchy_x
  have htend_x : Tendsto (fun s : ℝ => spatialPart4 (η s)) atTop (𝓝 xStar) := hxStar
  have hcont_mk : Continuous (fun p : ℝ × Vec3 => mkSpacetimePt4 p.1 p.2) := by
    have hlin : (fun p : ℝ × Vec3 => mkSpacetimePt4 p.1 p.2) = fun p =>
        p.1 • basisE4 0 + p.2 0 • basisE4 1 + p.2 1 • basisE4 2 + p.2 2 • basisE4 3 := by
      ext p μ
      fin_cases μ <;> simp [mkSpacetimePt4, basisE4]
    rw [hlin]
    exact ((((continuous_fst.smul continuous_const).add
      (((coordCLM3 0).continuous.comp continuous_snd).smul continuous_const)).add
      (((coordCLM3 1).continuous.comp continuous_snd).smul continuous_const)).add
      (((coordCLM3 2).continuous.comp continuous_snd).smul continuous_const))
  have htend_mk : Tendsto (fun s : ℝ => mkSpacetimePt4 (η s 0) (spatialPart4 (η s))) atTop
      (𝓝 (mkSpacetimePt4 tStar xStar)) :=
    (hcont_mk.continuousAt.tendsto).comp (htend0.prodMk_nhds htend_x)
  have htend_η : Tendsto η atTop (𝓝 (mkSpacetimePt4 tStar xStar)) := by
    simpa [eq_mkSpacetimePt4_self] using htend_mk
  have htend_eik :
      Tendsto (fun s : ℝ => ‖spatialPart4 (η s)‖ + r₀ * (1 - kasnerScale (r₀ / 3) (η s 0)))
        atTop (𝓝 (‖xStar‖ + r₀ * (1 - kasnerScale (r₀ / 3) tStar))) :=
    htend_x.norm.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub htend_u))
  have heik_le : ‖xStar‖ + r₀ * (1 - kasnerScale (r₀ / 3) tStar) ≤
      ‖spatialPart4 (η 0)‖ + r₀ * (1 - kasnerScale (r₀ / 3) (η 0 0)) := by
    refine le_of_tendsto htend_eik ?_
    filter_upwards [Filter.mem_atTop (0 : ℝ)] with s hs
    exact (hstep le_rfl hs).2
  have hstar_mem : mkSpacetimePt4 tStar xStar ∈ kasnerFutureDoD4 r₀ := by
    refine ⟨?_, ?_, ?_⟩
    · simp [ht_star_nn]
    · simp [ht_star_lt]
    · simp only [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
      exact lt_of_le_of_lt heik_le h0_mem.2.2
  exact ⟨hall_mem, tStar, xStar, hstar_mem, htend_η⟩

/-- **Past-inextendible causal reachability (open slab `{0 < p 0 < r₀ / 3}` parameterization)**:
Every differentiable past-directed causal curve `η : [0, ∞) → {0 < p 0 < r₀ / 3}` starting in
`kasnerFutureDoD4 r₀` that is past-inextendible in `{0 < p 0 < r₀ / 3}` (i.e. has no past endpoint
with `0 < q 0 < r₀ / 3`) remains inside `kasnerFutureDoD4 r₀` for all `s ≥ 0` and converges as
`s → +∞` to an initial-slice endpoint `(0, xStar)` with `xStar ∈ B(0, (126 / 125) r₀)`. -/
theorem past_inextendible_pos_tends_to_initial_ball_kasnerDoD4
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {η : ℝ → SpacetimePt4}
    (h0_mem : η 0 ∈ kasnerFutureDoD4 r₀)
    (hdiff : ∀ μ : Fin 4, ∀ s ≥ 0, DifferentiableAt ℝ (fun τ => η τ μ) s)
    (hpos : ∀ s ≥ 0, 0 < η s 0)
    (hpast : ∀ s ≥ 0, deriv (fun τ => η τ 0) s ≤ 0)
    (hcausal : ∀ s ≥ 0,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c (r₀ / 3) (η s) α β *
          deriv (fun τ => η τ α) s * deriv (fun τ => η τ β) s ≤ 0)
    (hinext : ∀ q : SpacetimePt4, 0 < q 0 → q 0 < r₀ / 3 → ¬ Tendsto η atTop (𝓝 q)) :
    (∀ s ≥ 0, η s ∈ kasnerFutureDoD4 r₀) ∧
    ∃ xStar ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀),
      Tendsto η atTop (𝓝 (mkSpacetimePt4 0 xStar)) := by
  obtain ⟨hall, tStar, xStar, hstar_mem, htend⟩ :=
    tendsto_of_past_causal_nonneg_kasnerDoD4 hc hr₀ h0_mem hdiff
      (fun s hs => le_of_lt (hpos s hs)) hpast hcausal
  have ht_zero : tStar = 0 := by
    by_contra hne
    have ht_pos : 0 < tStar := lt_of_le_of_ne hstar_mem.1 (Ne.symm hne)
    exact hinext (mkSpacetimePt4 tStar xStar) (by simpa using ht_pos) (by simpa using hstar_mem.2.1) htend
  subst ht_zero
  exact ⟨hall, xStar, (mkSpacetimePt4_zero_mem_kasnerFutureDoD4 hr₀ xStar).mp hstar_mem, htend⟩

/-- **Past-inextendible causal reachability (full Kasner slab `{p 0 < r₀ / 3}` parameterization)**:
Every differentiable past-directed causal curve `η : [0, ∞) → kasnerSlab4 (r₀ / 3)` starting in
`kasnerFutureDoD4 r₀` that is past-inextendible in `kasnerSlab4 (r₀ / 3)` crosses the initial
Cauchy slice `t = 0` at a finite parameter `sStar ≥ 0` strictly inside `B(0, (126 / 125) r₀)`, while
remaining in `kasnerFutureDoD4 r₀` throughout `[0, sStar]`. -/
theorem past_inextendible_slab_reaches_initial_ball_kasnerDoD4
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {η : ℝ → SpacetimePt4}
    (h0_mem : η 0 ∈ kasnerFutureDoD4 r₀)
    (hdiff : ∀ μ : Fin 4, ∀ s ≥ 0, DifferentiableAt ℝ (fun τ => η τ μ) s)
    (hpast : ∀ s ≥ 0, deriv (fun τ => η τ 0) s ≤ 0)
    (hcausal : ∀ s ≥ 0,
      ∑ α : Fin 4, ∑ β : Fin 4,
        kasnerMetric4 c (r₀ / 3) (η s) α β *
          deriv (fun τ => η τ α) s * deriv (fun τ => η τ β) s ≤ 0)
    (hinext : ∀ q ∈ kasnerSlab4 (r₀ / 3), ¬ Tendsto η atTop (𝓝 q)) :
    ∃ sStar ≥ 0,
      η sStar 0 = 0 ∧
      spatialPart4 (η sStar) ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀) ∧
      ∀ s ∈ Icc 0 sStar, η s ∈ kasnerFutureDoD4 r₀ := by
  have hex_neg : ∃ s₁ ≥ 0, η s₁ 0 < 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨_, tStar, xStar, hstar_mem, htend⟩ :=
      tendsto_of_past_causal_nonneg_kasnerDoD4 hc hr₀ h0_mem hdiff hnone hpast hcausal
    exact hinext (mkSpacetimePt4 tStar xStar) (kasnerFutureDoD4_subset_slab r₀ hstar_mem) htend
  obtain ⟨s₁, hs₁_nn, hs₁_neg⟩ := hex_neg
  let Z : Set ℝ := {s ∈ Icc 0 s₁ | η s 0 ≤ 0}
  have hZ_ne : Z.Nonempty := ⟨s₁, ⟨hs₁_nn, le_rfl⟩, le_of_lt hs₁_neg⟩
  have hZ_bdd : BddBelow Z := ⟨0, fun s hs => hs.1.1⟩
  have hcont0_Icc : ContinuousOn (fun τ => η τ 0) (Icc 0 s₁) := fun s hs =>
    (hdiff 0 s hs.1).continuousAt.continuousWithinAt
  have hZ_closed : IsClosed Z := by
    have hZ_eq : Z = Icc 0 s₁ ∩ {s : ℝ | η s 0 ≤ 0} := rfl
    rw [hZ_eq]
    exact hcont0_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let sStar : ℝ := sInf Z
  have hs_mem : sStar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hs_nn : 0 ≤ sStar := hs_mem.1.1
  have hs_le1 : sStar ≤ s₁ := hs_mem.1.2
  have hs_zero : η sStar 0 = 0 := by
    refine le_antisymm hs_mem.2 ?_
    by_contra hlt
    push Not at hlt
    have hs_pos : 0 < sStar := by
      by_contra h0
      have heq0 : sStar = 0 := le_antisymm (not_lt.mp h0) hs_nn
      rw [heq0] at hlt
      linarith [h0_mem.1]
    have hcont_at : ContinuousAt (fun τ => η τ 0) sStar := (hdiff 0 sStar hs_nn).continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hcont_at (-(η sStar 0) / 2) (by linarith)
    let s' : ℝ := max 0 (sStar - δ / 2)
    have hs'_nn : 0 ≤ s' := le_max_left _ _
    have hs'_lt : s' < sStar := max_lt hs_pos (by linarith)
    have hs'_dist : dist s' sStar < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : sStar - δ / 2 ≤ s' := le_max_right _ _
      linarith
    have hval := hδ_ball hs'_dist
    rw [Real.dist_eq] at hval
    have hs'_le0 : η s' 0 ≤ 0 := by linarith [(abs_lt.mp hval).2]
    have hs'_in_Z : s' ∈ Z := ⟨⟨hs'_nn, le_trans (le_of_lt hs'_lt) hs_le1⟩, hs'_le0⟩
    linarith [csInf_le hZ_bdd hs'_in_Z]
  have hall_nn : ∀ s ∈ Icc 0 sStar, 0 ≤ η s 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · linarith
    · by_contra hneg
      push Not at hneg
      have hs_Z : s ∈ Z := ⟨⟨hs.1, le_trans hs.2 hs_le1⟩, le_of_lt hneg⟩
      linarith [csInf_le hZ_bdd hs_Z]
  have hanti0 : ∀ s ∈ Icc 0 sStar, η s 0 ≤ η 0 0 := by
    intro s hs
    have hmono_neg : MonotoneOn (fun τ => -(η τ 0)) (Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
        (fun τ hτ => (hdiff 0 τ hτ.1).continuousAt.neg.continuousWithinAt)
        (fun τ hτ => (hdiff 0 τ (interior_subset hτ).1).neg.differentiableWithinAt)
        fun τ hτ => by rw [deriv.fun_neg]; linarith [hpast τ (interior_subset hτ).1]
    have hle := hmono_neg ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    linarith
  have hall_DoD : ∀ s ∈ Icc 0 sStar, η s ∈ kasnerFutureDoD4 r₀ := by
    intro s hs
    have h2 := (past_causal_displacement_kasner_two_time hc hr₀ hs.1
      (fun μ τ hτ => hdiff μ τ hτ.1)
      h0_mem.2.1 (hall_nn s hs)
      (fun τ hτ => hpast τ hτ.1)
      (fun τ hτ => hcausal τ hτ.1)).2
    exact ⟨hall_nn s hs, lt_of_le_of_lt (hanti0 s hs) h0_mem.2.1, lt_of_le_of_lt h2 h0_mem.2.2⟩
  have hstar_DoD : η sStar ∈ kasnerFutureDoD4 r₀ := hall_DoD sStar ⟨hs_nn, le_rfl⟩
  have hstar_eq : mkSpacetimePt4 0 (spatialPart4 (η sStar)) = η sStar := by
    rw [← hs_zero]; exact eq_mkSpacetimePt4_self (η sStar)
  rw [← hstar_eq] at hstar_DoD
  exact ⟨sStar, hs_nn, hs_zero,
    (mkSpacetimePt4_zero_mem_kasnerFutureDoD4 hr₀ _).mp hstar_DoD, hall_DoD⟩


/-! ### 2. Closed-form wave-coordinate Kasner metric `kasnerWaveMetric4` -/

/-- Synchronous Kasner time `t(τ) = (r₀ / 3) * (1 - exp(-3 τ / r₀))` as a function of wave time `τ`. -/
def kasnerTimeOfWave (r₀ τ : ℝ) : ℝ :=
  (r₀ / 3) * (1 - Real.exp (-(3 * τ / r₀)))

/-- Inverse wave time `τ(t) = -(r₀ / 3) * log (1 - 3 t / r₀)` for `t < r₀ / 3`. -/
def kasnerWaveTimeOfSync (r₀ t : ℝ) : ℝ :=
  -(r₀ / 3) * Real.log (1 - 3 * t / r₀)

/-- Diffeomorphism `(τ, x) ↦ (t(τ), x)` mapping `[0, ∞) × ℝ³` onto `[0, r₀ / 3) × ℝ³`. -/
def kasnerOfWavePt4 (r₀ : ℝ) (q : SpacetimePt4) : SpacetimePt4 :=
  mkSpacetimePt4 (kasnerTimeOfWave r₀ (q 0)) (spatialPart4 q)

/-- Inverse diffeomorphism `(t, x) ↦ (τ(t), x)` mapping `[0, r₀ / 3) × ℝ³` onto `[0, ∞) × ℝ³`. -/
def kasnerWaveOfSyncPt4 (r₀ : ℝ) (p : SpacetimePt4) : SpacetimePt4 :=
  mkSpacetimePt4 (kasnerWaveTimeOfSync r₀ (p 0)) (spatialPart4 p)

/-- Wave-coordinate future causal domain of dependence of `{0} × B(0, (126 / 125) r₀)`:
`kasnerWaveFutureDoD4 r₀ = {q | 0 ≤ q 0 ∧ ‖spatialPart4 q‖ + r₀ (1 - exp(-q 0 / r₀)) < (126 / 125) r₀}`. -/
def kasnerWaveFutureDoD4 (r₀ : ℝ) : Set SpacetimePt4 :=
  {q : SpacetimePt4 |
    0 ≤ q 0 ∧
    ‖spatialPart4 q‖ + r₀ * (1 - Real.exp (-(q 0 / r₀))) < (126 / 125 : ℝ) * r₀}

def kasnerWaveSign : Fin 4 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 1

def kasnerWaveExpCoeff : Fin 4 → ℝ
  | 0 => -6
  | 1 => -4
  | 2 => -4
  | 3 => 2

/-- Closed-form 4D axisymmetric Kasner metric in global harmonic/wave coordinates `(τ, x¹..x³)`:
`g̃ = c² diag(-e^{-6 τ / r₀}, e^{-4 τ / r₀}, e^{-4 τ / r₀}, e^{2 τ / r₀})`. -/
def kasnerWaveMetric4 (c r₀ : ℝ) : Sym2Field4 :=
  fun q => Matrix.diagonal fun μ : Fin 4 =>
    c ^ 2 * kasnerWaveSign μ * Real.exp (kasnerWaveExpCoeff μ * (q 0) / r₀)

/-- Contracted harmonic/wave gauge vector `Γ^ρ(g4)(q) = ∑_{α,β} (g4 q)⁻¹ α β * christoffel4 g4 q ρ α β`. -/
def harmonicGaugeVec4 (g4 : Sym2Field4) (q : SpacetimePt4) (ρ : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (g4 q)⁻¹ α β * christoffel4 g4 q ρ α β

lemma kasnerTimeOfWave_lt {r₀ : ℝ} (hr₀ : 0 < r₀) (τ : ℝ) :
    kasnerTimeOfWave r₀ τ < r₀ / 3 := by
  unfold kasnerTimeOfWave
  have hexp : 0 < Real.exp (-(3 * τ / r₀)) := Real.exp_pos _
  nlinarith

lemma kasnerScale_kasnerTimeOfWave {r₀ : ℝ} (hr₀ : 0 < r₀) (τ : ℝ) :
    kasnerScale (r₀ / 3) (kasnerTimeOfWave r₀ τ) = Real.exp (-(τ / r₀)) := by
  unfold kasnerScale kasnerTimeOfWave
  have hT_ne : (r₀ / 3 : ℝ) ≠ 0 := by linarith
  have hfrac : (r₀ / 3 - r₀ / 3 * (1 - Real.exp (-(3 * τ / r₀)))) / (r₀ / 3) =
      Real.exp (-(3 * τ / r₀)) := by
    field_simp [hT_ne]; ring
  rw [hfrac, ← Real.exp_mul]
  congr 1
  ring

lemma kasnerOfWavePt4_mapsTo_DoD {r₀ : ℝ} (hr₀ : 0 < r₀) :
    MapsTo (kasnerOfWavePt4 r₀) (kasnerWaveFutureDoD4 r₀) (kasnerFutureDoD4 r₀) := by
  intro q hq
  refine ⟨?_, ?_, ?_⟩
  · simp only [kasnerOfWavePt4, mkSpacetimePt4_zero, kasnerTimeOfWave]
    have hle1 : Real.exp (-(3 * q 0 / r₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ 3 * q 0 / r₀ := div_nonneg (by linarith [hq.1]) (le_of_lt hr₀)
        linarith)
    nlinarith
  · simp only [kasnerOfWavePt4, mkSpacetimePt4_zero]
    exact kasnerTimeOfWave_lt hr₀ (q 0)
  · simp only [kasnerOfWavePt4, mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4,
      kasnerScale_kasnerTimeOfWave hr₀ (q 0)]
    exact hq.2

lemma kasnerWaveOfSyncPt4_left_inv {r₀ : ℝ} (hr₀ : 0 < r₀) (q : SpacetimePt4) :
    kasnerWaveOfSyncPt4 r₀ (kasnerOfWavePt4 r₀ q) = q := by
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have h1 : 1 - 3 * kasnerTimeOfWave r₀ (q 0) / r₀ = Real.exp (-(3 * q 0 / r₀)) := by
    unfold kasnerTimeOfWave; field_simp [hr_ne]; ring
  have h0 : kasnerWaveTimeOfSync r₀ (kasnerTimeOfWave r₀ (q 0)) = q 0 := by
    unfold kasnerWaveTimeOfSync
    rw [h1, Real.log_exp]; field_simp [hr_ne]
  unfold kasnerWaveOfSyncPt4 kasnerOfWavePt4
  simp only [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, h0]
  exact eq_mkSpacetimePt4_self q

lemma kasnerOfWavePt4_right_inv {r₀ : ℝ} (hr₀ : 0 < r₀) {p : SpacetimePt4}
    (hp : p 0 < r₀ / 3) :
    kasnerOfWavePt4 r₀ (kasnerWaveOfSyncPt4 r₀ p) = p := by
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hpos : 0 < 1 - 3 * p 0 / r₀ := by
    rw [sub_pos, div_lt_one hr₀]; linarith
  have h1 : -(3 * kasnerWaveTimeOfSync r₀ (p 0) / r₀) = Real.log (1 - 3 * p 0 / r₀) := by
    unfold kasnerWaveTimeOfSync; field_simp [hr_ne]
  have h0 : kasnerTimeOfWave r₀ (kasnerWaveTimeOfSync r₀ (p 0)) = p 0 := by
    unfold kasnerTimeOfWave
    rw [h1, Real.exp_log hpos]; field_simp [hr_ne]; ring
  unfold kasnerOfWavePt4 kasnerWaveOfSyncPt4
  simp only [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4, h0]
  exact eq_mkSpacetimePt4_self p

private lemma inv_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) (q : SpacetimePt4) :
    (kasnerWaveMetric4 c r₀ q)⁻¹ =
      Matrix.diagonal fun μ : Fin 4 =>
        (c ^ 2)⁻¹ * kasnerWaveSign μ * Real.exp (-(kasnerWaveExpCoeff μ * (q 0) / r₀)) := by
  apply Matrix.inv_eq_right_inv
  unfold kasnerWaveMetric4
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext μ
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hexp : Real.exp (kasnerWaveExpCoeff μ * (q 0) / r₀) *
      Real.exp (-(kasnerWaveExpCoeff μ * (q 0) / r₀)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsign : kasnerWaveSign μ * kasnerWaveSign μ = 1 := by
    fin_cases μ <;> norm_num [kasnerWaveSign]
  calc (c ^ 2 * kasnerWaveSign μ * Real.exp (kasnerWaveExpCoeff μ * (q 0) / r₀)) *
         ((c ^ 2)⁻¹ * kasnerWaveSign μ * Real.exp (-(kasnerWaveExpCoeff μ * (q 0) / r₀)))
      = (c ^ 2 * (c ^ 2)⁻¹) * (kasnerWaveSign μ * kasnerWaveSign μ) *
          (Real.exp (kasnerWaveExpCoeff μ * (q 0) / r₀) *
           Real.exp (-(kasnerWaveExpCoeff μ * (q 0) / r₀))) := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hc2_ne, hsign, hexp]; ring

private lemma pderivE4_kasnerWave_entry (c r₀ : ℝ) (_hr₀ : 0 < r₀)
    (α μ ν : Fin 4) (q : SpacetimePt4) :
    pderivE4 α (fun r => kasnerWaveMetric4 c r₀ r μ ν) q =
      if α = 0 ∧ μ = ν then
        (kasnerWaveExpCoeff μ / r₀) * (c ^ 2 * kasnerWaveSign μ *
          Real.exp (kasnerWaveExpCoeff μ * (q 0) / r₀))
      else 0 := by
  by_cases hμν : μ = ν
  · subst hμν
    have hfn : (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r μ μ) =
        fun r => (c ^ 2 * kasnerWaveSign μ) *
          Real.exp ((kasnerWaveExpCoeff μ / r₀) * coordCLM4 0 r) := by
      ext r; simp [kasnerWaveMetric4, div_eq_mul_inv, mul_assoc, mul_comm]
    rw [hfn]
    unfold pderivE4
    have hd_in : HasFDerivAt (fun r : SpacetimePt4 => (kasnerWaveExpCoeff μ / r₀) * coordCLM4 0 r)
        ((kasnerWaveExpCoeff μ / r₀) • coordCLM4 0) q :=
      (coordCLM4 0).hasFDerivAt.const_mul (kasnerWaveExpCoeff μ / r₀)
    have hd_exp : HasFDerivAt
        (fun r : SpacetimePt4 => Real.exp ((kasnerWaveExpCoeff μ / r₀) * coordCLM4 0 r))
        (Real.exp ((kasnerWaveExpCoeff μ / r₀) * coordCLM4 0 q) •
          ((kasnerWaveExpCoeff μ / r₀) • coordCLM4 0)) q :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt q hd_in
    have hd_tot := hd_exp.const_mul (c ^ 2 * kasnerWaveSign μ)
    rw [hd_tot.fderiv]
    by_cases hα : α = 0
    · subst hα
      simp only [true_and, ↓reduceIte, _root_.smul_apply, coordCLM4_apply,
        basisE4_apply, smul_eq_mul, mul_one]
      ring_nf
    · simp [hα, Ne.symm hα, basisE4_apply]
  · have hfn : (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r μ ν) = fun _ => 0 := by
      ext r; simp [kasnerWaveMetric4, Matrix.diagonal_apply_ne _ hμν]
    rw [hfn, pderivE4_const]
    simp [hμν]

def kasnerWaveChrisFormula (r₀ : ℝ) (τ : ℝ) (ρ α β : Fin 4) : ℝ :=
  if ρ = 0 then
    if α = 0 ∧ β = 0 then -(3 / r₀)
    else if α = β then
      (kasnerWaveExpCoeff α / (2 * r₀)) * Real.exp ((6 + kasnerWaveExpCoeff α) * τ / r₀)
    else 0
  else
    if (α = 0 ∧ β = ρ) ∨ (β = 0 ∧ α = ρ) then kasnerWaveExpCoeff ρ / (2 * r₀)
    else 0

private lemma kasnerWave_chris_0ii {c : ℝ} (r₀ : ℝ) (hc2_ne : c ^ 2 ≠ 0) (a τ : ℝ) :
    (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * -1 * Real.exp (-(-6 * τ / r₀)) *
      -(a / r₀ * (c ^ 2 * 1 * Real.exp (a * τ / r₀)))) =
    a / (2 * r₀) * Real.exp ((6 + a) * τ / r₀) := by
  have hexp : Real.exp (-(-6 * τ / r₀)) * Real.exp (a * τ / r₀) =
      Real.exp ((6 + a) * τ / r₀) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * -1 * Real.exp (-(-6 * τ / r₀)) *
         -(a / r₀ * (c ^ 2 * 1 * Real.exp (a * τ / r₀))))
      = (1 / 2 : ℝ) * ((c ^ 2 * (c ^ 2)⁻¹) * (a / r₀) *
          (Real.exp (-(-6 * τ / r₀)) * Real.exp (a * τ / r₀))) := by ring
    _ = a / (2 * r₀) * Real.exp ((6 + a) * τ / r₀) := by
          rw [mul_inv_cancel₀ hc2_ne, hexp]; ring

private lemma kasnerWave_chris_diag {c : ℝ} (r₀ : ℝ) (hc2_ne : c ^ 2 ≠ 0) (s a τ : ℝ)
    (hs : s * s = 1) :
    (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * s * Real.exp (-(a * τ / r₀)) *
      (a / r₀ * (c ^ 2 * s * Real.exp (a * τ / r₀)))) =
    a / (2 * r₀) := by
  have hexp : Real.exp (-(a * τ / r₀)) * Real.exp (a * τ / r₀) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * s * Real.exp (-(a * τ / r₀)) *
         (a / r₀ * (c ^ 2 * s * Real.exp (a * τ / r₀))))
      = (1 / 2 : ℝ) * ((c ^ 2 * (c ^ 2)⁻¹) * (s * s) * (a / r₀) *
          (Real.exp (-(a * τ / r₀)) * Real.exp (a * τ / r₀))) := by ring
    _ = a / (2 * r₀) := by rw [mul_inv_cancel₀ hc2_ne, hs, hexp]; ring

lemma christoffel4_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (q : SpacetimePt4) (ρ α β : Fin 4) :
    christoffel4 (kasnerWaveMetric4 c r₀) q ρ α β = kasnerWaveChrisFormula r₀ (q 0) ρ α β := by
  unfold christoffel4
  simp only [inv_kasnerWaveMetric4 hc, pderivE4_kasnerWave_entry c r₀ hr₀, Matrix.diagonal_apply]
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  fin_cases ρ <;> fin_cases α <;> fin_cases β <;>
    simp [kasnerWaveChrisFormula, kasnerWaveSign, kasnerWaveExpCoeff]
  · have h := kasnerWave_chris_diag r₀ hc2_ne (-1) (-6) (q 0) (by norm_num)
    have h2 : (-6 : ℝ) / (2 * r₀) = -(3 / r₀) := by field_simp [hr_ne]; ring
    rw [← h2]; convert h using 1; ring_nf
  · convert kasnerWave_chris_0ii r₀ hc2_ne (-4) (q 0) using 1; ring_nf
  · convert kasnerWave_chris_0ii r₀ hc2_ne (-4) (q 0) using 1; ring_nf
  · convert kasnerWave_chris_0ii r₀ hc2_ne 2 (q 0) using 1; ring_nf
  · convert kasnerWave_chris_diag r₀ hc2_ne 1 (-4) (q 0) (by norm_num) using 1; ring_nf
  · convert kasnerWave_chris_diag r₀ hc2_ne 1 (-4) (q 0) (by norm_num) using 1; ring_nf
  · convert kasnerWave_chris_diag r₀ hc2_ne 1 (-4) (q 0) (by norm_num) using 1; ring_nf
  · convert kasnerWave_chris_diag r₀ hc2_ne 1 (-4) (q 0) (by norm_num) using 1; ring_nf
  · convert kasnerWave_chris_diag r₀ hc2_ne 1 2 (q 0) (by norm_num) using 1; ring_nf
  · convert kasnerWave_chris_diag r₀ hc2_ne 1 2 (q 0) (by norm_num) using 1; ring_nf

/-- `kasnerWaveMetric4 c r₀` satisfies the global harmonic/wave coordinate gauge condition
`harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) q ρ = 0` identically on `ℝ^{1+3}`. -/
theorem harmonicGaugeVec4_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (q : SpacetimePt4) (ρ : Fin 4) :
    harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) q ρ = 0 := by
  unfold harmonicGaugeVec4
  simp only [inv_kasnerWaveMetric4 hc, christoffel4_kasnerWaveMetric4 hc hr₀,
    Matrix.diagonal_apply]
  fin_cases ρ
  · simp only [Fin.zero_eta, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, kasnerWaveChrisFormula, kasnerWaveSign, kasnerWaveExpCoeff]
    have he1 : Real.exp (-(-4 * q 0 / r₀)) * Real.exp ((6 + -4) * q 0 / r₀) =
        Real.exp (-(-6 * q 0 / r₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (-(2 * q 0 / r₀)) * Real.exp ((6 + 2) * q 0 / r₀) =
        Real.exp (-(-6 * q 0 / r₀)) := by
      rw [← Real.exp_add]; congr 1; ring
    trans ((c ^ 2)⁻¹ * (3 / r₀) * Real.exp (-(-6 * q 0 / r₀)) +
        (c ^ 2)⁻¹ * (-4 / (2 * r₀)) *
          (Real.exp (-(-4 * q 0 / r₀)) * Real.exp ((6 + -4) * q 0 / r₀)) +
        (c ^ 2)⁻¹ * (-4 / (2 * r₀)) *
          (Real.exp (-(-4 * q 0 / r₀)) * Real.exp ((6 + -4) * q 0 / r₀)) +
        (c ^ 2)⁻¹ * (2 / (2 * r₀)) *
          (Real.exp (-(2 * q 0 / r₀)) * Real.exp ((6 + 2) * q 0 / r₀)))
    · ring
    · rw [he1, he3]; ring
  · simp [Fin.sum_univ_four, kasnerWaveChrisFormula]
  · simp [Fin.sum_univ_four, kasnerWaveChrisFormula]
  · simp [Fin.sum_univ_four, kasnerWaveChrisFormula]

lemma isLorentzianMetric4_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) :
    IsLorentzianMetric4 (kasnerWaveMetric4 c r₀) Set.univ where
  symm _ _ := by unfold kasnerWaveMetric4; exact Matrix.isSymm_diagonal _
  det_neg q _ := by
    unfold kasnerWaveMetric4
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    dsimp [kasnerWaveSign, kasnerWaveExpCoeff]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have he0 : 0 < Real.exp (-6 * q 0 / r₀) := Real.exp_pos _
    have he1 : 0 < Real.exp (-4 * q 0 / r₀) := Real.exp_pos _
    have he3 : 0 < Real.exp (2 * q 0 / r₀) := Real.exp_pos _
    nlinarith [mul_pos (mul_pos (mul_pos hc2 he0) (mul_pos hc2 he1))
      (mul_pos (mul_pos hc2 he1) (mul_pos hc2 he3))]
  exists_timelike q _ := by
    refine ⟨fun μ => if μ = 0 then 1 else 0, ?_⟩
    unfold kasnerWaveMetric4
    simp [dotProduct, Matrix.mulVec_diagonal, kasnerWaveSign]
    positivity
  spatial_posDef q _ := by
    let E : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of fun μ i => if μ.val = i.val + 1 then 1 else 0
    refine ⟨E, ?_⟩
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsHermitian]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [E, kasnerWaveMetric4, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Fin.sum_univ_four]
    · have hquad : dotProduct (star v) ((Eᵀ * kasnerWaveMetric4 c r₀ q * E).mulVec v) =
          (c ^ 2 * Real.exp (-4 * q 0 / r₀)) * (v 0) ^ 2 +
          (c ^ 2 * Real.exp (-4 * q 0 / r₀)) * (v 1) ^ 2 +
          (c ^ 2 * Real.exp (2 * q 0 / r₀)) * (v 2) ^ 2 := by
        simp only [star_trivial, E, kasnerWaveMetric4, dotProduct, Matrix.mulVec,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, kasnerWaveSign, kasnerWaveExpCoeff]
        norm_num
        ring
      rw [hquad]
      have hc1 : 0 < c ^ 2 * Real.exp (-4 * q 0 / r₀) := by positivity
      have hc3 : 0 < c ^ 2 * Real.exp (2 * q 0 / r₀) := by positivity
      have hnn0 : 0 ≤ (c ^ 2 * Real.exp (-4 * q 0 / r₀)) * (v 0) ^ 2 := by positivity
      have hnn1 : 0 ≤ (c ^ 2 * Real.exp (-4 * q 0 / r₀)) * (v 1) ^ 2 := by positivity
      have hnn2 : 0 ≤ (c ^ 2 * Real.exp (2 * q 0 / r₀)) * (v 2) ^ 2 := by positivity
      by_cases hv0 : v 0 ≠ 0
      · have hp0 : 0 < (c ^ 2 * Real.exp (-4 * q 0 / r₀)) * (v 0) ^ 2 :=
          mul_pos hc1 (sq_pos_of_ne_zero hv0)
        linarith
      · by_cases hv1 : v 1 ≠ 0
        · have hp1 : 0 < (c ^ 2 * Real.exp (-4 * q 0 / r₀)) * (v 1) ^ 2 :=
            mul_pos hc1 (sq_pos_of_ne_zero hv1)
          linarith
        · have hv2 : v 2 ≠ 0 := by
            intro hv2; apply hv; ext i; fin_cases i <;> simp_all
          have hp2 : 0 < (c ^ 2 * Real.exp (2 * q 0 / r₀)) * (v 2) ^ 2 :=
            mul_pos hc3 (sq_pos_of_ne_zero hv2)
          linarith

private lemma pderivE4_kasnerWaveChris (r₀ : ℝ) (hr₀ : 0 < r₀)
    (α ρ β σ : Fin 4) (q : SpacetimePt4) :
    pderivE4 α (fun r => kasnerWaveChrisFormula r₀ (r 0) ρ β σ) q =
      if α = 0 ∧ ρ = 0 ∧ β = σ ∧ β ≠ 0 then
        (kasnerWaveExpCoeff β * (6 + kasnerWaveExpCoeff β) / (2 * r₀ ^ 2)) *
          Real.exp ((6 + kasnerWaveExpCoeff β) * (q 0) / r₀)
      else 0 := by
  by_cases hcond : ρ = 0 ∧ β = σ ∧ β ≠ 0
  · rcases hcond with ⟨rfl, rfl, hβ0⟩
    have hfn : (fun r : SpacetimePt4 => kasnerWaveChrisFormula r₀ (r 0) 0 β β) =
        fun r => (kasnerWaveExpCoeff β / (2 * r₀)) *
          Real.exp (((6 + kasnerWaveExpCoeff β) / r₀) * coordCLM4 0 r) := by
      ext r; simp [kasnerWaveChrisFormula, hβ0, div_eq_mul_inv, mul_assoc, mul_comm]
    rw [hfn]
    unfold pderivE4
    have hd_in : HasFDerivAt
        (fun r : SpacetimePt4 => ((6 + kasnerWaveExpCoeff β) / r₀) * coordCLM4 0 r)
        (((6 + kasnerWaveExpCoeff β) / r₀) • coordCLM4 0) q :=
      (coordCLM4 0).hasFDerivAt.const_mul _
    have hd_exp : HasFDerivAt
        (fun r : SpacetimePt4 => Real.exp (((6 + kasnerWaveExpCoeff β) / r₀) * coordCLM4 0 r))
        (Real.exp (((6 + kasnerWaveExpCoeff β) / r₀) * coordCLM4 0 q) •
          (((6 + kasnerWaveExpCoeff β) / r₀) • coordCLM4 0)) q :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt q hd_in
    have hd_tot := hd_exp.const_mul (kasnerWaveExpCoeff β / (2 * r₀))
    rw [hd_tot.fderiv]
    by_cases hα : α = 0
    · subst hα
      simp [hβ0, _root_.smul_apply, coordCLM4_apply, basisE4_apply]
      field_simp [ne_of_gt hr₀]
    · simp [hα, Ne.symm hα, basisE4_apply]
  · have hconst : ∃ C : ℝ,
        (fun r : SpacetimePt4 => kasnerWaveChrisFormula r₀ (r 0) ρ β σ) = fun _ => C := by
      refine ⟨kasnerWaveChrisFormula r₀ 0 ρ β σ, ?_⟩
      ext r
      fin_cases ρ <;> fin_cases β <;> fin_cases σ <;>
        first
        | exfalso; exact hcond ⟨rfl, rfl, by decide⟩
        | simp [kasnerWaveChrisFormula]
    rcases hconst with ⟨C, hC⟩
    rw [hC, pderivE4_const]
    have hfalse : ¬(α = 0 ∧ ρ = 0 ∧ β = σ ∧ β ≠ 0) := fun h => hcond h.2
    simp [hfalse]

/-- `kasnerWaveMetric4 c r₀` solves the exact 4D Lorentzian Einstein vacuum equations
`Ric^{(4)} = 0` on all of `ℝ^{1+3}`. -/
theorem satisfiesEinsteinVacuum4_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) :
    SatisfiesEinsteinVacuum4 (kasnerWaveMetric4 c r₀) Set.univ where
  lorentzian := isLorentzianMetric4_kasnerWaveMetric4 hc
  ricci_eq_zero q _ α β := by
    unfold ricci4 riemann4
    have hch : ∀ (μ γ δ : Fin 4),
        (fun r => christoffel4 (kasnerWaveMetric4 c r₀) r μ γ δ) =
          fun r => kasnerWaveChrisFormula r₀ (r 0) μ γ δ := by
      intro μ γ δ; ext r; exact christoffel4_kasnerWaveMetric4 hc hr₀ r μ γ δ
    simp_rw [hch]
    simp only [pderivE4_kasnerWaveChris r₀ hr₀, christoffel4_kasnerWaveMetric4 hc hr₀]
    have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
    fin_cases α <;> fin_cases β <;>
      simp [Fin.sum_univ_four, kasnerWaveChrisFormula, kasnerWaveExpCoeff] <;>
      (set E1 := Real.exp ((6 + -4) * q 0 / r₀)
       set E2 := Real.exp (2 * q 0 / r₀)
       set E3 := Real.exp ((6 + 2) * q 0 / r₀)
       set E8 := Real.exp (8 * q 0 / r₀)
       try (field_simp [hr_ne]; try ring))

lemma inducesSynchronousData3_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) :
    InducesSynchronousData3 (kasnerWaveMetric4 c r₀) c
      (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀) Set.univ where
  c_pos := hc
  lapse_eq x _ := by simp [kasnerWaveMetric4, kasnerWaveSign, kasnerWaveExpCoeff]
  shift_eq x _ i := by
    refine ⟨?_, ?_⟩ <;> simp [kasnerWaveMetric4]
  metric_eq x _ i j := by
    fin_cases i <;> fin_cases j <;>
      simp [kasnerWaveMetric4, flatScaledMetric3, kasnerWaveSign, kasnerWaveExpCoeff]
  secondFund_eq x _ i j := by
    rw [pderivE4_kasnerWave_entry c r₀ hr₀]
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
    fin_cases i <;> fin_cases j <;>
      simp [kasnerCoreSecondFund3, kasnerWaveSign, kasnerWaveExpCoeff] <;>
      (field_simp [hc_ne, hr_ne]; try ring)

/-! ### 3. The 4D Harmonic Ricci Identity and Wave-Gauge Initial Derivatives -/

private lemma matrix_mul_inv_of_det_ne_zero {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.det ≠ 0) :
    A * A⁻¹ = 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.mul_adjugate,
      smul_smul, inv_mul_cancel₀ h, one_smul]

private lemma matrix_inv_mul_of_det_ne_zero {A : Matrix (Fin 4) (Fin 4) ℝ} (h : A.det ≠ 0) :
    A⁻¹ * A = 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.adjugate_mul,
      smul_smul, inv_mul_cancel₀ h, one_smul]

private lemma pderivE4_add {f₁ f₂ : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (h₁ : DifferentiableAt ℝ f₁ q) (h₂ : DifferentiableAt ℝ f₂ q) (α : Fin 4) :
    pderivE4 α (fun r => f₁ r + f₂ r) q = pderivE4 α f₁ q + pderivE4 α f₂ q := by
  unfold pderivE4
  rw [show (fun r => f₁ r + f₂ r) = f₁ + f₂ from rfl, (h₁.hasFDerivAt.add h₂.hasFDerivAt).fderiv]
  simp

private lemma pderivE4_sub {f₁ f₂ : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (h₁ : DifferentiableAt ℝ f₁ q) (h₂ : DifferentiableAt ℝ f₂ q) (α : Fin 4) :
    pderivE4 α (fun r => f₁ r - f₂ r) q = pderivE4 α f₁ q - pderivE4 α f₂ q := by
  unfold pderivE4
  rw [show (fun r => f₁ r - f₂ r) = f₁ - f₂ from rfl, (h₁.hasFDerivAt.sub h₂.hasFDerivAt).fderiv]
  simp

private lemma pderivE4_mul {f₁ f₂ : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (h₁ : DifferentiableAt ℝ f₁ q) (h₂ : DifferentiableAt ℝ f₂ q) (α : Fin 4) :
    pderivE4 α (fun r => f₁ r * f₂ r) q =
      pderivE4 α f₁ q * f₂ q + f₁ q * pderivE4 α f₂ q := by
  unfold pderivE4
  rw [show (fun r => f₁ r * f₂ r) = f₁ * f₂ from rfl, (h₁.hasFDerivAt.mul h₂.hasFDerivAt).fderiv]
  simp
  ring

private lemma pderivE4_const_mul {f : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (h : DifferentiableAt ℝ f q) (c : ℝ) (α : Fin 4) :
    pderivE4 α (fun r => c * f r) q = c * pderivE4 α f q := by
  unfold pderivE4
  rw [(h.hasFDerivAt.const_mul c).fderiv]
  simp

private lemma pderivE4_sum {ι : Type*} (s : Finset ι) {f : ι → SpacetimePt4 → ℝ}
    {q : SpacetimePt4} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) q) (α : Fin 4) :
    pderivE4 α (fun r => ∑ i ∈ s, f i r) q = ∑ i ∈ s, pderivE4 α (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pderivE4_const]
  | @insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) q := hf a (Finset.mem_insert_self a s)
    have hfs : DifferentiableAt ℝ (fun r => ∑ i ∈ s, f i r) q :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [pderivE4_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma pderivE4_eq_of_eventuallyEq {f₁ f₂ : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (h : f₁ =ᶠ[𝓝 q] f₂) (α : Fin 4) :
    pderivE4 α f₁ q = pderivE4 α f₂ q := by
  unfold pderivE4
  rw [h.fderiv_eq]

private lemma pderivE4_comm {f : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (hf : ContDiffAt ℝ 2 f q) (α β : Fin 4) :
    pderivE4 α (pderivE4 β f) q = pderivE4 β (pderivE4 α f) q := by
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) q := hf.fderiv_right (by norm_num)
  have hd_f : DifferentiableAt ℝ (fderiv ℝ f) q := hdf.differentiableAt one_ne_zero
  have happ_β : HasFDerivAt (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 β))
      (ContinuousLinearMap.apply ℝ ℝ (basisE4 β)) (fderiv ℝ f q) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisE4 β)).hasFDerivAt
  have happ_α : HasFDerivAt (fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 α))
      (ContinuousLinearMap.apply ℝ ℝ (basisE4 α)) (fderiv ℝ f q) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).hasFDerivAt
  change (fderiv ℝ ((fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 β)) ∘ fderiv ℝ f) q) (basisE4 α) =
         (fderiv ℝ ((fun L : SpacetimePt4 →L[ℝ] ℝ => L (basisE4 α)) ∘ fderiv ℝ f) q) (basisE4 β)
  rw [(happ_β.comp q hd_f.hasFDerivAt).fderiv,
      (happ_α.comp q hd_f.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact (hf.isSymmSndFDerivAt (by simp)) (basisE4 α) (basisE4 β)

private lemma contDiffAt_det4 {G : Sym2Field4} {q : SpacetimePt4} {k : ℕ∞}
    (hG : ∀ μ ν : Fin 4, ContDiffAt ℝ k (fun r => G r μ ν) q) :
    ContDiffAt ℝ k (fun r => (G r).det) q := by
  have hdet : (fun r => (G r).det) =
      fun r => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, G r (σ i) i := by
    ext r; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : (fun r => ∏ i : Fin 4, G r (σ i) i) =
      fun r => ((G r (σ 0) 0 * G r (σ 1) 1) * G r (σ 2) 2) * G r (σ 3) 3 := by
    ext r; rw [Fin.prod_univ_four]
  rw [hprod]
  exact (((hG _ _).mul (hG _ _)).mul (hG _ _)).mul (hG _ _)

private lemma contDiffAt_inv_sym2Field4 {G : Sym2Field4} {q : SpacetimePt4} {k : ℕ∞}
    (hG : ∀ μ ν : Fin 4, ContDiffAt ℝ k (fun r => G r μ ν) q)
    (hdet_ne : (G q).det ≠ 0) (σ τ : Fin 4) :
    ContDiffAt ℝ k (fun r => (G r)⁻¹ σ τ) q := by
  have hdet_cd : ContDiffAt ℝ k (fun r => (G r).det) q := contDiffAt_det4 hG
  have hadj_cd : ContDiffAt ℝ k (fun r => (G r).adjugate σ τ) q := by
    have hadj : (fun r => (G r).adjugate σ τ) =
        fun r => ((G r).updateRow τ (Pi.single σ 1)).det := by
      ext r; exact Matrix.adjugate_apply (G r) σ τ
    rw [hadj]
    refine contDiffAt_det4 (G := fun r => (G r).updateRow τ (Pi.single σ 1)) fun μ ν => ?_
    by_cases hμ : μ = τ
    · subst hμ; simp [Matrix.updateRow_self]; exact contDiffAt_const
    · simp [Matrix.updateRow_ne hμ]; exact hG μ ν
  have heq : (fun r => (G r)⁻¹ σ τ) =
      fun r => ((G r).det)⁻¹ * (G r).adjugate σ τ := by
    ext r
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact (hdet_cd.inv hdet_ne).mul hadj_cd

private lemma pderivE4_inv_sym2Field4 {G : Sym2Field4} {q : SpacetimePt4}
    (hG : ∀ μ ν : Fin 4, ContDiffAt ℝ 1 (fun r => G r μ ν) q)
    (hdet_ne : (G q).det ≠ 0) (α σ τ : Fin 4) :
    pderivE4 α (fun r => (G r)⁻¹ σ τ) q =
      -∑ γ : Fin 4, ∑ δ : Fin 4,
        (G q)⁻¹ σ γ * pderivE4 α (fun r => G r γ δ) q * (G q)⁻¹ δ τ := by
  have hdet_cd := contDiffAt_det4 hG
  have hopen : ∀ᶠ r in 𝓝 q, (G r).det ≠ 0 :=
    hdet_cd.continuousAt.eventually_ne hdet_ne
  have hd_G : ∀ γ δ : Fin 4, DifferentiableAt ℝ (fun r => G r γ δ) q :=
    fun γ δ => (hG γ δ).differentiableAt one_ne_zero
  have hd_B : ∀ γ δ : Fin 4, DifferentiableAt ℝ (fun r => (G r)⁻¹ γ δ) q :=
    fun γ δ => (contDiffAt_inv_sym2Field4 hG hdet_ne γ δ).differentiableAt one_ne_zero
  have hprod_deriv : ∀ γ : Fin 4,
      (∑ δ : Fin 4, pderivE4 α (fun r => G r γ δ) q * (G q)⁻¹ δ τ) +
      (∑ δ : Fin 4, G q γ δ * pderivE4 α (fun r => (G r)⁻¹ δ τ) q) = 0 := by
    intro γ
    have hev : (fun r => ∑ δ : Fin 4, G r γ δ * (G r)⁻¹ δ τ) =ᶠ[𝓝 q]
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) γ τ := by
      filter_upwards [hopen] with r hr
      have hm := matrix_mul_inv_of_det_ne_zero hr
      exact congr_fun (congr_fun hm γ) τ
    have hp0 : pderivE4 α (fun r => ∑ δ : Fin 4, G r γ δ * (G r)⁻¹ δ τ) q = 0 := by
      rw [pderivE4_eq_of_eventuallyEq hev α, pderivE4_const]
    rw [pderivE4_sum Finset.univ (fun δ _ => (hd_G γ δ).fun_mul (hd_B δ τ)) α] at hp0
    simp_rw [pderivE4_mul (hd_G γ _) (hd_B _ τ) α] at hp0
    rwa [Finset.sum_add_distrib] at hp0
  have hinv_mul : (G q)⁻¹ * G q = 1 :=
    matrix_inv_mul_of_det_ne_zero hdet_ne
  have hlhs : ∑ γ : Fin 4, (G q)⁻¹ σ γ *
      (∑ δ : Fin 4, G q γ δ * pderivE4 α (fun r => (G r)⁻¹ δ τ) q) =
      pderivE4 α (fun r => (G r)⁻¹ σ τ) q := by
    calc ∑ γ : Fin 4, (G q)⁻¹ σ γ *
            (∑ δ : Fin 4, G q γ δ * pderivE4 α (fun r => (G r)⁻¹ δ τ) q)
        = ∑ δ : Fin 4, (∑ γ : Fin 4, (G q)⁻¹ σ γ * G q γ δ) *
            pderivE4 α (fun r => (G r)⁻¹ δ τ) q := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ δ : Fin 4, ((G q)⁻¹ * G q) σ δ * pderivE4 α (fun r => (G r)⁻¹ δ τ) q := rfl
      _ = ∑ δ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) σ δ *
            pderivE4 α (fun r => (G r)⁻¹ δ τ) q := by rw [hinv_mul]
      _ = pderivE4 α (fun r => (G r)⁻¹ σ τ) q := by simp [Matrix.one_apply]
  rw [← hlhs]
  have hzero_sum : ∑ γ : Fin 4, (G q)⁻¹ σ γ *
      ((∑ δ : Fin 4, pderivE4 α (fun r => G r γ δ) q * (G q)⁻¹ δ τ) +
       (∑ δ : Fin 4, G q γ δ * pderivE4 α (fun r => (G r)⁻¹ δ τ) q)) = 0 := by
    simp_rw [hprod_deriv, mul_zero, Finset.sum_const_zero]
  have hexp : (∑ γ : Fin 4, (G q)⁻¹ σ γ *
      (∑ δ : Fin 4, pderivE4 α (fun r => G r γ δ) q * (G q)⁻¹ δ τ)) +
      (∑ γ : Fin 4, (G q)⁻¹ σ γ *
      (∑ δ : Fin 4, G q γ δ * pderivE4 α (fun r => (G r)⁻¹ δ τ) q)) = 0 := by
    rw [← Finset.sum_add_distrib]
    simpa [mul_add] using hzero_sum
  have hrw : (∑ γ : Fin 4, (G q)⁻¹ σ γ *
      (∑ δ : Fin 4, pderivE4 α (fun r => G r γ δ) q * (G q)⁻¹ δ τ)) =
      ∑ γ : Fin 4, ∑ δ : Fin 4,
        (G q)⁻¹ σ γ * pderivE4 α (fun r => G r γ δ) q * (G q)⁻¹ δ τ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => by ring
  linarith

/-- Explicit polynomial expression for the lower-order quadratic first-derivative term
`Q_{μν}(A, B, D)` in the 4D Harmonic Ricci Identity
`2 Ric_{μν}(G) - G_{μρ} ∂_ν Γ^ρ(G) - G_{νρ} ∂_μ Γ^ρ(G) = - ∑_{α,β} (G⁻¹)^{αβ} ∂_α ∂_β G_{μν} + Q_{μν}(G, G⁻¹, ∂G)`. -/
def harmonicLowerOrder4
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (D : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (μ ν : Fin 4) : ℝ :=
  let dB : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α σ τ =>
    -∑ γ : Fin 4, ∑ δ : Fin 4, B σ γ * D α γ δ * B δ τ
  let Γ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β =>
    (1 / 2 : ℝ) * ∑ σ : Fin 4, B ρ σ * (D α β σ + D β α σ - D σ α β)
  let dΓ1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α ρ β σ =>
    (1 / 2 : ℝ) * ∑ τ : Fin 4, dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ)
  let dH1 : Fin 4 → Fin 4 → ℝ := fun κ ρ =>
    ∑ α : Fin 4, ∑ β : Fin 4, (dB κ α β * Γ ρ α β + B α β * dΓ1 κ ρ α β)
  2 * (∑ α : Fin 4,
        (dΓ1 α α ν μ - dΓ1 ν α α μ +
          ∑ κ : Fin 4, (Γ α α κ * Γ κ ν μ - Γ α ν κ * Γ κ α μ))) -
    (∑ ρ : Fin 4, A μ ρ * dH1 ν ρ) -
    (∑ ρ : Fin 4, A ν ρ * dH1 μ ρ)

/-- **The 4D Choquet-Bruhat Harmonic Ricci Identity**:
For any `C²` symmetric Lorentzian (or nondegenerate) metric `G` on an open set `U ⊆ ℝ^{1+3}` and
every `q ∈ U`, `μ ν : Fin 4`:
`2 * ricci4 G q μ ν - ∑ ρ, G q μ ρ * ∂_ν Γ^ρ(G)(q) - ∑ ρ, G q ν ρ * ∂_μ Γ^ρ(G)(q) =
  - ∑_{α,β} (G q)⁻¹ α β * ∂_α ∂_β G_{μν}(q) + harmonicLowerOrder4 (G q) (G q)⁻¹ (∂G(q)) μ ν`. -/
theorem two_mul_ricci4_sub_harmonic_deriv_eq
    {G : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    (hsymm : ∀ r ∈ U, (G r).IsSymm)
    (hdet : ∀ r ∈ U, (G r).det ≠ 0)
    (hcd : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U)
    {q : SpacetimePt4} (hq : q ∈ U) (μ ν : Fin 4) :
    2 * ricci4 G q μ ν -
      (∑ ρ : Fin 4, G q μ ρ * pderivE4 ν (fun r => harmonicGaugeVec4 G r ρ) q) -
      (∑ ρ : Fin 4, G q ν ρ * pderivE4 μ (fun r => harmonicGaugeVec4 G r ρ) q) =
    -(∑ α : Fin 4, ∑ β : Fin 4,
        (G q)⁻¹ α β * pderivE4 α (pderivE4 β (fun r => G r μ ν)) q) +
      harmonicLowerOrder4 (G q) (G q)⁻¹
        (fun α => Matrix.of fun β γ => pderivE4 α (fun r => G r β γ) q) μ ν := by
  have hG_cd : ∀ α β : Fin 4, ContDiffAt ℝ 2 (fun r => G r α β) q :=
    fun α β => (hcd α β).contDiffAt (hU.mem_nhds hq)
  have hG_cd1 : ∀ α β : Fin 4, ContDiffAt ℝ 1 (fun r => G r α β) q :=
    fun α β => (hG_cd α β).of_le (by norm_num)
  have hdG_diff : ∀ α β γ : Fin 4, DifferentiableAt ℝ (pderivE4 α (fun r => G r β γ)) q := by
    intro α β γ
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ (fun r => G r β γ)) q :=
      (hG_cd β γ).fderiv_right (by norm_num)
    have hfn : pderivE4 α (fun r => G r β γ) =
        fun r => (ContinuousLinearMap.apply ℝ ℝ (basisE4 α)) (fderiv ℝ (fun r => G r β γ) r) := rfl
    rw [hfn]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).differentiableAt).comp q
      (hdf.differentiableAt one_ne_zero)
  have hB_diff : ∀ σ τ : Fin 4, DifferentiableAt ℝ (fun r => (G r)⁻¹ σ τ) q :=
    fun σ τ => (contDiffAt_inv_sym2Field4 hG_cd (hdet q hq) σ τ).differentiableAt (by norm_num)
  let A := G q
  let B := (G q)⁻¹
  let D : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun α => Matrix.of fun β γ => pderivE4 α (fun r => G r β γ) q
  let ddG : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun α β γ δ => pderivE4 α (pderivE4 β (fun r => G r γ δ)) q
  let dB : Fin 4 → Fin 4 → Fin 4 → ℝ := fun α σ τ =>
    -∑ γ : Fin 4, ∑ δ : Fin 4, B σ γ * D α γ δ * B δ τ
  let Γ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β =>
    (1 / 2 : ℝ) * ∑ σ : Fin 4, B ρ σ * (D α β σ + D β α σ - D σ α β)
  let dΓ1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α ρ β σ =>
    (1 / 2 : ℝ) * ∑ τ : Fin 4, dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ)
  let dΓ2 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun α ρ β σ =>
    (1 / 2 : ℝ) * ∑ τ : Fin 4, B ρ τ * (ddG α β σ τ + ddG α σ β τ - ddG α τ β σ)
  have hChris_diff : ∀ ρ β σ : Fin 4,
      DifferentiableAt ℝ (fun r => christoffel4 G r ρ β σ) q ∧
      ∀ α : Fin 4, pderivE4 α (fun r => christoffel4 G r ρ β σ) q = dΓ1 α ρ β σ + dΓ2 α ρ β σ := by
    intro ρ β σ
    have hterm_diff : ∀ τ : Fin 4, DifferentiableAt ℝ
        (fun r => (G r)⁻¹ ρ τ *
          (pderivE4 β (fun s => G s σ τ) r +
           pderivE4 σ (fun s => G s β τ) r -
           pderivE4 τ (fun s => G s β σ) r)) q :=
      fun τ => (hB_diff ρ τ).fun_mul (((hdG_diff β σ τ).fun_add (hdG_diff σ β τ)).fun_sub (hdG_diff τ β σ))
    refine ⟨(DifferentiableAt.fun_sum fun τ _ => hterm_diff τ).const_mul (1 / 2 : ℝ), fun α => ?_⟩
    unfold christoffel4
    rw [pderivE4_const_mul (DifferentiableAt.fun_sum fun τ _ => hterm_diff τ) (1 / 2 : ℝ) α,
        pderivE4_sum Finset.univ (fun τ _ => hterm_diff τ) α]
    have hsum_eq : (∑ τ : Fin 4, pderivE4 α
        (fun r => (G r)⁻¹ ρ τ *
          (pderivE4 β (fun s => G s σ τ) r +
           pderivE4 σ (fun s => G s β τ) r -
           pderivE4 τ (fun s => G s β σ) r)) q) =
        (∑ τ : Fin 4, dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ)) +
        (∑ τ : Fin 4, B ρ τ * (ddG α β σ τ + ddG α σ β τ - ddG α τ β σ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [pderivE4_mul (hB_diff ρ τ)
            (((hdG_diff β σ τ).fun_add (hdG_diff σ β τ)).fun_sub (hdG_diff τ β σ)) α,
          pderivE4_inv_sym2Field4 hG_cd1 (hdet q hq) α ρ τ,
          pderivE4_sub ((hdG_diff β σ τ).fun_add (hdG_diff σ β τ)) (hdG_diff τ β σ) α,
          pderivE4_add (hdG_diff β σ τ) (hdG_diff σ β τ) α]
      rfl
    rw [hsum_eq]
    dsimp [dΓ1, dΓ2]
    ring
  have hHarm_deriv : ∀ κ ρ : Fin 4,
      pderivE4 κ (fun r => harmonicGaugeVec4 G r ρ) q =
        (∑ α : Fin 4, ∑ β : Fin 4, (dB κ α β * Γ ρ α β + B α β * dΓ1 κ ρ α β)) +
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 κ ρ α β) := by
    intro κ ρ
    unfold harmonicGaugeVec4
    rw [pderivE4_sum Finset.univ
      (fun α _ => DifferentiableAt.fun_sum fun β _ =>
        (hB_diff α β).fun_mul (hChris_diff ρ α β).1) κ]
    simp_rw [pderivE4_sum Finset.univ
      (fun β _ => (hB_diff _ β).fun_mul (hChris_diff ρ _ β).1) κ]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [pderivE4_mul (hB_diff α β) (hChris_diff ρ α β).1 κ,
        pderivE4_inv_sym2Field4 hG_cd1 (hdet q hq) κ α β,
        (hChris_diff ρ α β).2 κ]
    have hΓ_eq : christoffel4 G q ρ α β = Γ ρ α β := rfl
    rw [hΓ_eq]
    dsimp [dB, B, D]
    ring
  have hRic_eq : ricci4 G q μ ν =
      ∑ α : Fin 4,
        (dΓ1 α α ν μ - dΓ1 ν α α μ +
          ∑ κ : Fin 4, (Γ α α κ * Γ κ ν μ - Γ α ν κ * Γ κ α μ)) +
      ∑ α : Fin 4, (dΓ2 α α ν μ - dΓ2 ν α α μ) := by
    unfold ricci4 riemann4
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [(hChris_diff α ν μ).2 α, (hChris_diff α α μ).2 ν]
    have hΓ : ∀ a b c : Fin 4, christoffel4 G q a b c = Γ a b c := fun _ _ _ => rfl
    simp only [hΓ]
    ring
  have hAB : A * B = 1 := matrix_mul_inv_of_det_ne_zero (hdet q hq)
  have hB_symm : B.IsSymm := (hsymm q hq).inv
  have hB_comm : ∀ α β : Fin 4, B β α = B α β := fun α β => congr_fun (congr_fun hB_symm α) β
  have hddG_comm : ∀ α β γ δ : Fin 4, ddG α β γ δ = ddG β α γ δ :=
    fun α β γ δ => pderivE4_comm (hG_cd γ δ) α β
  have hddG_symm : ∀ α β γ δ : Fin 4, ddG α β γ δ = ddG α β δ γ := by
    intro α β γ δ
    have hev2 : pderivE4 β (fun r => G r γ δ) =ᶠ[𝓝 q] pderivE4 β (fun r => G r δ γ) := by
      filter_upwards [hU.mem_nhds hq] with r hr
      have hev_r : (fun s => G s γ δ) =ᶠ[𝓝 r] fun s => G s δ γ := by
        filter_upwards [hU.mem_nhds hr] with s hs
        exact congr_fun (congr_fun (hsymm s hs).symm γ) δ
      exact pderivE4_eq_of_eventuallyEq hev_r β
    exact pderivE4_eq_of_eventuallyEq hev2 α
  have hAdΓ2 : ∀ κ η α β : Fin 4,
      ∑ ρ : Fin 4, A κ ρ * dΓ2 η ρ α β =
        (1 / 2 : ℝ) * (ddG η α β κ + ddG η β α κ - ddG η κ α β) := by
    intro κ η α β
    change ∑ ρ : Fin 4, A κ ρ *
        ((1 / 2 : ℝ) * ∑ τ : Fin 4, B ρ τ * (ddG η α β τ + ddG η β α τ - ddG η τ α β)) =
      (1 / 2 : ℝ) * (ddG η α β κ + ddG η β α κ - ddG η κ α β)
    have hpull : (∑ ρ : Fin 4, A κ ρ *
        ((1 / 2 : ℝ) * ∑ τ : Fin 4, B ρ τ * (ddG η α β τ + ddG η β α τ - ddG η τ α β))) =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, A κ ρ *
          ∑ τ : Fin 4, B ρ τ * (ddG η α β τ + ddG η β α τ - ddG η τ α β) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ _ => by ring
    rw [hpull]
    congr 1
    calc ∑ ρ : Fin 4, A κ ρ * ∑ τ : Fin 4, B ρ τ * (ddG η α β τ + ddG η β α τ - ddG η τ α β)
        = ∑ τ : Fin 4, (∑ ρ : Fin 4, A κ ρ * B ρ τ) *
            (ddG η α β τ + ddG η β α τ - ddG η τ α β) := by
          trans (∑ ρ : Fin 4, ∑ τ : Fin 4,
            (A κ ρ * B ρ τ) * (ddG η α β τ + ddG η β α τ - ddG η τ α β))
          · refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ τ : Fin 4, (A * B) κ τ * (ddG η α β τ + ddG η β α τ - ddG η τ α β) := rfl
      _ = ∑ τ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) κ τ *
            (ddG η α β τ + ddG η β α τ - ddG η τ α β) := by rw [hAB]
      _ = ddG η α β κ + ddG η β α κ - ddG η κ α β := by
          rw [Finset.sum_eq_single κ]
          · rw [Matrix.one_apply_eq, one_mul]
          · intro τ _ hτ; rw [Matrix.one_apply_ne (Ne.symm hτ), zero_mul]
          · intro h; exact False.elim (h (Finset.mem_univ κ))
  have hAdH2 : ∀ κ η : Fin 4,
      ∑ ρ : Fin 4, A κ ρ * (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 η ρ α β) =
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          B α β * (ddG η α β κ + ddG η β α κ - ddG η κ α β) := by
    intro κ η
    calc ∑ ρ : Fin 4, A κ ρ * (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 η ρ α β)
        = ∑ α : Fin 4, ∑ β : Fin 4, B α β * (∑ ρ : Fin 4, A κ ρ * dΓ2 η ρ α β) := by
          trans (∑ ρ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, A κ ρ * (B α β * dΓ2 η ρ α β))
          · refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
            B α β * (ddG η α β κ + ddG η β α κ - ddG η κ α β) := by
          trans (∑ α : Fin 4, ∑ β : Fin 4,
            (1 / 2 : ℝ) * (B α β * (ddG η α β κ + ddG η β α κ - ddG η κ α β)))
          · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            rw [hAdΓ2]; ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
  rw [hRic_eq]
  simp_rw [hHarm_deriv]
  have hsplit : ∀ κ : Fin 4,
      (∑ ρ : Fin 4, G q κ ρ *
        ((∑ α : Fin 4, ∑ β : Fin 4, (dB (if κ = μ then ν else μ) α β * Γ ρ α β +
            B α β * dΓ1 (if κ = μ then ν else μ) ρ α β)) +
         (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 (if κ = μ then ν else μ) ρ α β))) =
      (∑ ρ : Fin 4, A κ ρ *
        (∑ α : Fin 4, ∑ β : Fin 4, (dB (if κ = μ then ν else μ) α β * Γ ρ α β +
            B α β * dΓ1 (if κ = μ then ν else μ) ρ α β))) +
      (∑ ρ : Fin 4, A κ ρ *
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 (if κ = μ then ν else μ) ρ α β)) := by
    intro κ; simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  have hsp1 : (∑ ρ : Fin 4, G q μ ρ *
      ((∑ α : Fin 4, ∑ β : Fin 4, (dB ν α β * Γ ρ α β + B α β * dΓ1 ν ρ α β)) +
       (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 ν ρ α β))) =
      (∑ ρ : Fin 4, A μ ρ * (∑ α : Fin 4, ∑ β : Fin 4, (dB ν α β * Γ ρ α β + B α β * dΓ1 ν ρ α β))) +
      (∑ ρ : Fin 4, A μ ρ * (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 ν ρ α β)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  have hsp2 : (∑ ρ : Fin 4, G q ν ρ *
      ((∑ α : Fin 4, ∑ β : Fin 4, (dB μ α β * Γ ρ α β + B α β * dΓ1 μ ρ α β)) +
       (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 μ ρ α β))) =
      (∑ ρ : Fin 4, A ν ρ * (∑ α : Fin 4, ∑ β : Fin 4, (dB μ α β * Γ ρ α β + B α β * dΓ1 μ ρ α β))) +
      (∑ ρ : Fin 4, A ν ρ * (∑ α : Fin 4, ∑ β : Fin 4, B α β * dΓ2 μ ρ α β)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; rfl
  rw [hsp1, hsp2, hAdH2 μ ν, hAdH2 ν μ]
  have hQ_def : harmonicLowerOrder4 (G q) (G q)⁻¹
      (fun α => Matrix.of fun β γ => pderivE4 α (fun r => G r β γ) q) μ ν =
      harmonicLowerOrder4 A B D μ ν := rfl
  rw [hQ_def]
  unfold harmonicLowerOrder4
  dsimp only
  -- Now cancel all lower-order terms and match the 2nd-derivative sums:
  suffices hprincipal :
      2 * (∑ α : Fin 4, (dΓ2 α α ν μ - dΓ2 ν α α μ)) -
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4,
          B α β * (ddG ν α β μ + ddG ν β α μ - ddG ν μ α β)) -
        (1 / 2 : ℝ) * (∑ α : Fin 4, ∑ β : Fin 4,
          B α β * (ddG μ α β ν + ddG μ β α ν - ddG μ ν α β)) =
      -(∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α β μ ν) by
    linarith
  have hS1 : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α ν μ β) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α β μ := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hddG_comm α ν, hddG_symm ν α μ β]
  have hS2 : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α μ ν β) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ α β ν := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hddG_comm α μ, hddG_symm μ α ν β]
  have hW : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α β ν μ) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α β μ ν := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hddG_symm α β ν μ]
  have hSwap_ν : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν β α μ) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α β μ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hB_comm]
  have hSwap_μ : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ β α ν) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ α β ν := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hB_comm]
  have hCancel_ν : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α μ β) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α β μ := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hddG_symm ν α μ β]
  have hT_comm : (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ ν α β) =
      ∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν μ α β := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hddG_comm μ ν α β]
  have hexpand_first :
      2 * (∑ α : Fin 4, (dΓ2 α α ν μ - dΓ2 ν α α μ)) =
      (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α β μ) +
      (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ α β ν) -
      (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α β μ ν) -
      (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν μ α β) := by
    have hsplit_first :
        (∑ α : Fin 4, (dΓ2 α α ν μ - dΓ2 ν α α μ)) =
        (1 / 2 : ℝ) * ((∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α ν μ β) +
          (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α μ ν β) -
          (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG α β ν μ) -
          (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α μ β) -
          (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν μ α β) +
          (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν β α μ)) := by
      simp only [Fin.sum_univ_four, dΓ2]
      ring
    rw [hsplit_first, hS1, hS2, hW, hCancel_ν, hSwap_ν]
    ring
  have hexpand_second :
      (∑ α : Fin 4, ∑ β : Fin 4, B α β * (ddG ν α β μ + ddG ν β α μ - ddG ν μ α β)) =
      2 * (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α β μ) -
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν μ α β) := by
    have hsp : (∑ α : Fin 4, ∑ β : Fin 4, B α β * (ddG ν α β μ + ddG ν β α μ - ddG ν μ α β)) =
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν α β μ) +
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν β α μ) -
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν μ α β) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsp, hSwap_ν]; ring
  have hexpand_third :
      (∑ α : Fin 4, ∑ β : Fin 4, B α β * (ddG μ α β ν + ddG μ β α ν - ddG μ ν α β)) =
      2 * (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ α β ν) -
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG ν μ α β) := by
    have hsp : (∑ α : Fin 4, ∑ β : Fin 4, B α β * (ddG μ α β ν + ddG μ β α ν - ddG μ ν α β)) =
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ α β ν) +
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ β α ν) -
        (∑ α : Fin 4, ∑ β : Fin 4, B α β * ddG μ ν α β) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsp, hSwap_μ, hT_comm]; ring
  rw [hexpand_first, hexpand_second, hexpand_third]
  ring

/-! ### 4. Wave-Gauge Initial 1-Jet Determination and 1D-Iterated Causal-Cone Calculus -/

private def mkVec3Coord (x₁ x₂ x₃ : ℝ) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x₁, x₂, x₃]

@[simp] private lemma mkVec3Coord_zero (x₁ x₂ x₃ : ℝ) :
    mkVec3Coord x₁ x₂ x₃ 0 = x₁ := rfl

@[simp] private lemma mkVec3Coord_one (x₁ x₂ x₃ : ℝ) :
    mkVec3Coord x₁ x₂ x₃ 1 = x₂ := rfl

@[simp] private lemma mkVec3Coord_two (x₁ x₂ x₃ : ℝ) :
    mkVec3Coord x₁ x₂ x₃ 2 = x₃ := rfl

private lemma eq_mkVec3Coord_self (x : Vec3) :
    mkVec3Coord (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

private lemma continuous_mkSpacetimeCoord :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      mkSpacetimePt4 p.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) := by
  have hEq : (fun p : ℝ × ℝ × ℝ × ℝ =>
      mkSpacetimePt4 p.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) =
      fun p => p.1 • basisE4 0 + p.2.1 • basisE4 1 + p.2.2.1 • basisE4 2 + p.2.2.2 • basisE4 3 := by
    ext p μ; fin_cases μ <;> simp [mkSpacetimePt4, basisE4]
  rw [hEq]
  exact (((continuous_fst.smul continuous_const).add
    (continuous_snd.fst.smul continuous_const)).add
    (continuous_snd.snd.fst.smul continuous_const)).add
    (continuous_snd.snd.snd.smul continuous_const)

private lemma hasDerivAt_line_basisE4 {f : SpacetimePt4 → ℝ}
    (q₀ : SpacetimePt4) (α : Fin 4) (s₀ : ℝ)
    (hf : DifferentiableAt ℝ f (q₀ + s₀ • basisE4 α)) :
    HasDerivAt (fun s : ℝ => f (q₀ + s • basisE4 α))
      (pderivE4 α f (q₀ + s₀ • basisE4 α)) s₀ := by
  have hline : HasDerivAt (fun s : ℝ => q₀ + s • basisE4 α) (basisE4 α) s₀ := by
    have h1 : HasDerivAt (fun s : ℝ => s • basisE4 α) ((1 : ℝ) • basisE4 α) s₀ :=
      (hasDerivAt_id s₀).smul_const (basisE4 α)
    rw [one_smul] at h1
    simpa using h1.const_add q₀
  exact hf.hasFDerivAt.comp_hasDerivAt s₀ hline

private lemma mkSpacetimePt4_add_basisE4_zero (t s : ℝ) (x : Vec3) :
    mkSpacetimePt4 t x + s • basisE4 0 = mkSpacetimePt4 (t + s) x := by
  ext μ
  fin_cases μ <;> simp [mkSpacetimePt4, basisE4]

private lemma mkSpacetimePt4_add_basisE4_spatial (t s : ℝ) (x : Vec3) (i : Fin 3) :
    mkSpacetimePt4 t x + s • basisE4 ⟨i.val + 1, by omega⟩ =
      mkSpacetimePt4 t (x + s • EuclideanSpace.single i (1 : ℝ)) := by
  ext μ
  fin_cases μ <;> fin_cases i <;> simp [mkSpacetimePt4, basisE4]

/-- **Wave-gauge initial 1-jet determination**:
If a `C¹` symmetric 4D metric `G` on an open neighborhood `U` of `{0} × Ω` (`IsOpen Ω`) satisfies
the harmonic/wave coordinate condition `harmonicGaugeVec4 G (0, x) ρ = 0` on `Ω` and induces the
same synchronous `3 + 1` initial data `(g₀, k₀)` on `Ω` as `kasnerWaveMetric4 c r₀`, then BOTH
`G (0, x) = kasnerWaveMetric4 c r₀ (0, x)` and ALL four spacetime partial derivatives
`∂_α G_{μν}(0, x) = ∂_α (kasnerWaveMetric4 c r₀)_{μν}(0, x)` (`α, μ, ν ∈ Fin 4`) coincide on `Ω`. -/
theorem initial_jet1_eq_of_wave_gauge4
    {G : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {g₀ k₀ : Sym2Field3} {Ω : Set Vec3} (hΩ : IsOpen Ω)
    (hΩ_sub : ∀ x ∈ Ω, mkSpacetimePt4 0 x ∈ U)
    (hsymm : ∀ r ∈ U, (G r).IsSymm)
    (hcd1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun r => G r μ ν) U)
    (hharm : ∀ x ∈ Ω, ∀ ρ : Fin 4, harmonicGaugeVec4 G (mkSpacetimePt4 0 x) ρ = 0)
    (hind_G : InducesSynchronousData3 G c g₀ k₀ Ω)
    (hind_K : InducesSynchronousData3 (kasnerWaveMetric4 c r₀) c g₀ k₀ Ω) :
    ∀ x ∈ Ω,
      G (mkSpacetimePt4 0 x) = kasnerWaveMetric4 c r₀ (mkSpacetimePt4 0 x) ∧
      ∀ α μ ν : Fin 4,
        pderivE4 α (fun r => G r μ ν) (mkSpacetimePt4 0 x) =
          pderivE4 α (fun r => kasnerWaveMetric4 c r₀ r μ ν) (mkSpacetimePt4 0 x) := by
  have hG0 : ∀ y ∈ Ω,
      G (mkSpacetimePt4 0 y) = kasnerWaveMetric4 c r₀ (mkSpacetimePt4 0 y) := by
    intro y hy
    ext μ ν
    fin_cases μ <;> fin_cases ν
    · exact (hind_G.lapse_eq y hy).trans (hind_K.lapse_eq y hy).symm
    · exact (hind_G.shift_eq y hy 0).1.trans (hind_K.shift_eq y hy 0).1.symm
    · exact (hind_G.shift_eq y hy 1).1.trans (hind_K.shift_eq y hy 1).1.symm
    · exact (hind_G.shift_eq y hy 2).1.trans (hind_K.shift_eq y hy 2).1.symm
    · exact (hind_G.shift_eq y hy 0).2.trans (hind_K.shift_eq y hy 0).2.symm
    · exact (hind_G.metric_eq y hy 0 0).trans (hind_K.metric_eq y hy 0 0).symm
    · exact (hind_G.metric_eq y hy 0 1).trans (hind_K.metric_eq y hy 0 1).symm
    · exact (hind_G.metric_eq y hy 0 2).trans (hind_K.metric_eq y hy 0 2).symm
    · exact (hind_G.shift_eq y hy 1).2.trans (hind_K.shift_eq y hy 1).2.symm
    · exact (hind_G.metric_eq y hy 1 0).trans (hind_K.metric_eq y hy 1 0).symm
    · exact (hind_G.metric_eq y hy 1 1).trans (hind_K.metric_eq y hy 1 1).symm
    · exact (hind_G.metric_eq y hy 1 2).trans (hind_K.metric_eq y hy 1 2).symm
    · exact (hind_G.shift_eq y hy 2).2.trans (hind_K.shift_eq y hy 2).2.symm
    · exact (hind_G.metric_eq y hy 2 0).trans (hind_K.metric_eq y hy 2 0).symm
    · exact (hind_G.metric_eq y hy 2 1).trans (hind_K.metric_eq y hy 2 1).symm
    · exact (hind_G.metric_eq y hy 2 2).trans (hind_K.metric_eq y hy 2 2).symm
  have hK_diff : ∀ (q : SpacetimePt4) (μ ν : Fin 4),
      DifferentiableAt ℝ (fun r => kasnerWaveMetric4 c r₀ r μ ν) q := by
    intro q μ ν
    by_cases hμν : μ = ν
    · subst hμν
      have hfn : (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r μ μ) =
          fun r => (c ^ 2 * kasnerWaveSign μ) *
            Real.exp ((kasnerWaveExpCoeff μ / r₀) * coordCLM4 0 r) := by
        ext r; simp [kasnerWaveMetric4, div_eq_mul_inv, mul_assoc, mul_comm]
      rw [hfn]
      exact (((coordCLM4 0).differentiableAt.const_mul _).exp).const_mul _
    · have hfn : (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r μ ν) = fun _ => 0 := by
        ext r; simp [kasnerWaveMetric4, Matrix.diagonal_apply_ne _ hμν]
      rw [hfn]; exact differentiableAt_const 0
  intro x hx
  let q₀ := mkSpacetimePt4 0 x
  have hq₀U : q₀ ∈ U := hΩ_sub x hx
  have hG_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun r => G r μ ν) q₀ :=
    fun μ ν => ((hcd1 μ ν).contDiffAt (hU.mem_nhds hq₀U)).differentiableAt one_ne_zero
  refine ⟨hG0 x hx, ?_⟩
  have hspatial : ∀ (i : Fin 3) (μ ν : Fin 4),
      pderivE4 ⟨i.val + 1, by omega⟩ (fun r => G r μ ν) q₀ =
        pderivE4 ⟨i.val + 1, by omega⟩ (fun r => kasnerWaveMetric4 c r₀ r μ ν) q₀ := by
    intro i μ ν
    let α : Fin 4 := ⟨i.val + 1, by omega⟩
    let γV : ℝ → Vec3 := fun s => x + s • EuclideanSpace.single i (1 : ℝ)
    have hγ_cont : Continuous γV :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hγ_mem : ∀ᶠ s in 𝓝 (0 : ℝ), γV s ∈ Ω := by
      have h0 : γV 0 ∈ Ω := by simp [γV, hx]
      exact hγ_cont.continuousAt.eventually (hΩ.mem_nhds h0)
    have hev : (fun s : ℝ => G (q₀ + s • basisE4 α) μ ν) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => kasnerWaveMetric4 c r₀ (q₀ + s • basisE4 α) μ ν := by
      filter_upwards [hγ_mem] with s hs
      rw [show q₀ + s • basisE4 α = mkSpacetimePt4 0 (γV s) from
        mkSpacetimePt4_add_basisE4_spatial 0 s x i]
      exact congr_fun (congr_fun (hG0 (γV s) hs) μ) ν
    have hd1 : HasDerivAt (fun s : ℝ => G (q₀ + s • basisE4 α) μ ν)
        (pderivE4 α (fun r => G r μ ν) q₀) 0 := by
      simpa using hasDerivAt_line_basisE4 q₀ α 0 (by simpa using hG_diff μ ν)
    have hd2 : HasDerivAt (fun s : ℝ => kasnerWaveMetric4 c r₀ (q₀ + s • basisE4 α) μ ν)
        (pderivE4 α (fun r => kasnerWaveMetric4 c r₀ r μ ν) q₀) 0 := by
      simpa using hasDerivAt_line_basisE4 q₀ α 0 (hK_diff _ μ ν)
    exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
  have htime_ij : ∀ i j : Fin 3,
      pderivE4 0 (fun r => G r ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) q₀ =
        pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r
          ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) q₀ := by
    intro i j
    have h1 := hind_G.secondFund_eq x hx i j
    have h2 := hind_K.secondFund_eq x hx i j
    have h2c : (1 / (2 * c) : ℝ) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hc))
    exact mul_left_cancel₀ h2c (h1.trans h2.symm)
  have htime_symm : ∀ μ ν : Fin 4,
      pderivE4 0 (fun r => G r μ ν) q₀ = pderivE4 0 (fun r => G r ν μ) q₀ := by
    intro μ ν
    have hev : (fun r => G r μ ν) =ᶠ[𝓝 q₀] fun r => G r ν μ := by
      filter_upwards [hU.mem_nhds hq₀U] with r hr
      exact congr_fun (congr_fun (hsymm r hr).symm μ) ν
    exact pderivE4_eq_of_eventuallyEq hev 0
  have hK_symm : ∀ μ ν : Fin 4,
      pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r μ ν) q₀ =
        pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r ν μ) q₀ := by
    intro μ ν
    have hev : (fun r => kasnerWaveMetric4 c r₀ r μ ν) =ᶠ[𝓝 q₀]
        fun r => kasnerWaveMetric4 c r₀ r ν μ :=
      Filter.Eventually.of_forall fun r =>
        congr_fun (congr_fun (Matrix.isSymm_diagonal _).symm μ) ν
    exact pderivE4_eq_of_eventuallyEq hev 0
  have hinv_eq : (G q₀)⁻¹ =
      Matrix.diagonal fun μ : Fin 4 => (c ^ 2)⁻¹ * kasnerWaveSign μ := by
    rw [hG0 x hx, inv_kasnerWaveMetric4 hc q₀]
    ext μ ν
    simp [q₀, Matrix.diagonal_apply]
  have hinv_K : (kasnerWaveMetric4 c r₀ q₀)⁻¹ =
      Matrix.diagonal fun μ : Fin 4 => (c ^ 2)⁻¹ * kasnerWaveSign μ := by
    rw [inv_kasnerWaveMetric4 hc q₀]
    ext μ ν
    simp [q₀, Matrix.diagonal_apply]
  have hc2_ne : (c ^ 2 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (ne_of_gt hc))
  -- Deduce `∂_0 G_{00}(q₀) = ∂_0 G₀_{00}(q₀)` from `harmonicGaugeVec4 · q₀ 0 = 0`:
  have htime_00 :
      pderivE4 0 (fun r => G r 0 0) q₀ =
        pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r 0 0) q₀ := by
    have hdiff_harm :
        harmonicGaugeVec4 G q₀ 0 - harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) q₀ 0 = 0 := by
      rw [hharm x hx 0, harmonicGaugeVec4_kasnerWaveMetric4 hc hr₀ q₀ 0, sub_self]
    unfold harmonicGaugeVec4 christoffel4 at hdiff_harm
    rw [hinv_eq, hinv_K] at hdiff_harm
    have hs1 := hspatial 0; have hs2 := hspatial 1; have hs3 := hspatial 2
    have ht11 := htime_ij 0 0; have ht22 := htime_ij 1 1; have ht33 := htime_ij 2 2
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq,
      ↓reduceIte, kasnerWaveSign, zero_mul, add_zero, zero_add] at hdiff_harm
    dsimp at hs1 hs2 hs3 ht11 ht22 ht33
    rw [hs1 1 0, hs2 2 0, hs3 3 0, ht11, ht22, ht33] at hdiff_harm
    have hlin : (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * (c ^ 2)⁻¹) *
        (pderivE4 0 (fun r => G r 0 0) q₀ -
          pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r 0 0) q₀) = 0 := by
      linarith
    have hcoef_ne : (1 / 2 : ℝ) * ((c ^ 2)⁻¹ * (c ^ 2)⁻¹) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero hc2_ne hc2_ne)
    linarith [mul_eq_zero.mp hlin |>.resolve_left hcoef_ne]
  -- Deduce `∂_0 G_{0, i+1}(q₀) = ∂_0 G₀_{0, i+1}(q₀)` from `harmonicGaugeVec4 · q₀ (i+1) = 0`:
  have htime_0i : ∀ i : Fin 3,
      pderivE4 0 (fun r => G r 0 ⟨i.val + 1, by omega⟩) q₀ =
        pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r 0 ⟨i.val + 1, by omega⟩) q₀ := by
    intro i
    let ρ : Fin 4 := ⟨i.val + 1, by omega⟩
    have hdiff_harm :
        harmonicGaugeVec4 G q₀ ρ - harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) q₀ ρ = 0 := by
      rw [hharm x hx ρ, harmonicGaugeVec4_kasnerWaveMetric4 hc hr₀ q₀ ρ, sub_self]
    unfold harmonicGaugeVec4 christoffel4 at hdiff_harm
    rw [hinv_eq, hinv_K] at hdiff_harm
    have hs1 := hspatial 0; have hs2 := hspatial 1; have hs3 := hspatial 2
    dsimp at hs1 hs2 hs3
    have hcoef_ne : ((c ^ 2)⁻¹ * (c ^ 2)⁻¹) ≠ 0 := mul_ne_zero hc2_ne hc2_ne
    fin_cases i
    · dsimp [ρ] at hdiff_harm ⊢
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq,
        ↓reduceIte, kasnerWaveSign, zero_mul, add_zero, zero_add] at hdiff_harm
      rw [hs1 0 0, hs1 1 1, hs2 2 1, hs1 2 2, hs3 3 1, hs1 3 3] at hdiff_harm
      have hlin : ((c ^ 2)⁻¹ * (c ^ 2)⁻¹) *
          (pderivE4 0 (fun r => G r 0 1) q₀ -
            pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r 0 1) q₀) = 0 := by linarith
      linarith [mul_eq_zero.mp hlin |>.resolve_left hcoef_ne]
    · dsimp [ρ] at hdiff_harm ⊢
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq,
        ↓reduceIte, kasnerWaveSign, zero_mul, add_zero, zero_add] at hdiff_harm
      rw [hs2 0 0, hs1 1 2, hs2 1 1, hs2 2 2, hs3 3 2, hs2 3 3] at hdiff_harm
      have hlin : ((c ^ 2)⁻¹ * (c ^ 2)⁻¹) *
          (pderivE4 0 (fun r => G r 0 2) q₀ -
            pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r 0 2) q₀) = 0 := by linarith
      linarith [mul_eq_zero.mp hlin |>.resolve_left hcoef_ne]
    · dsimp [ρ] at hdiff_harm ⊢
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.diagonal_apply, Fin.reduceEq,
        ↓reduceIte, kasnerWaveSign, zero_mul, add_zero, zero_add] at hdiff_harm
      rw [hs3 0 0, hs1 1 3, hs3 1 1, hs2 2 3, hs3 2 2, hs3 3 3] at hdiff_harm
      have hlin : ((c ^ 2)⁻¹ * (c ^ 2)⁻¹) *
          (pderivE4 0 (fun r => G r 0 3) q₀ -
            pderivE4 0 (fun r => kasnerWaveMetric4 c r₀ r 0 3) q₀) = 0 := by linarith
      linarith [mul_eq_zero.mp hlin |>.resolve_left hcoef_ne]
  intro α μ ν
  fin_cases α
  · fin_cases μ <;> fin_cases ν
    · exact htime_00
    · exact htime_0i 0
    · exact htime_0i 1
    · exact htime_0i 2
    · exact (htime_symm 1 0).trans ((htime_0i 0).trans (hK_symm 0 1))
    · exact htime_ij 0 0
    · exact htime_ij 0 1
    · exact htime_ij 0 2
    · exact (htime_symm 2 0).trans ((htime_0i 1).trans (hK_symm 0 2))
    · exact htime_ij 1 0
    · exact htime_ij 1 1
    · exact htime_ij 1 2
    · exact (htime_symm 3 0).trans ((htime_0i 2).trans (hK_symm 0 3))
    · exact htime_ij 2 0
    · exact htime_ij 2 1
    · exact htime_ij 2 2
  · exact hspatial 0 μ ν
  · exact hspatial 1 μ ν
  · exact hspatial 2 μ ν

/-! #### 4B. Smooth causal-cone cutoff `coneCutoff` and 1D-iterated box integral calculus -/

private def coneCutoff (s : ℝ) : ℝ :=
  if 0 < s then s ^ 4 else 0

private def coneCutoffDeriv (s : ℝ) : ℝ :=
  if 0 < s then 4 * s ^ 3 else 0

private lemma coneCutoff_nonneg (s : ℝ) : 0 ≤ coneCutoff s := by
  unfold coneCutoff
  split_ifs with h
  · positivity
  · exact le_rfl

private lemma coneCutoff_pos_iff (s : ℝ) : 0 < coneCutoff s ↔ 0 < s := by
  unfold coneCutoff
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => pow_pos h 4⟩
  · exact ⟨fun hc => False.elim ((lt_irrefl 0) hc), fun hs => False.elim (h hs)⟩

private lemma coneCutoff_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : coneCutoff s = 0 := by
  simp [coneCutoff, not_lt.mpr hs]

private lemma coneCutoffDeriv_nonneg (s : ℝ) : 0 ≤ coneCutoffDeriv s := by
  unfold coneCutoffDeriv
  split_ifs with h
  · positivity
  · exact le_rfl

private lemma continuous_coneCutoffDeriv : Continuous coneCutoffDeriv := by
  have hEq : coneCutoffDeriv = fun s : ℝ => 4 * (max s 0) ^ 3 := by
    ext s
    unfold coneCutoffDeriv
    by_cases h : 0 < s
    · simp [h, max_eq_left (le_of_lt h)]
    · simp [h, max_eq_right (not_lt.mp h)]
  rw [hEq]
  exact continuous_const.mul ((continuous_id.max continuous_const).pow 3)

private lemma hasDerivAt_coneCutoff (s : ℝ) :
    HasDerivAt coneCutoff (coneCutoffDeriv s) s := by
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · have hev : coneCutoff =ᶠ[𝓝 s] fun t : ℝ => t ^ 4 := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
      have ht_pos : 0 < t := ht
      simp [coneCutoff, ht_pos]
    have hd : HasDerivAt (fun t : ℝ => t ^ 4) (4 * s ^ 3) s := by
      simpa using (hasDerivAt_pow 4 s)
    have hcd : coneCutoffDeriv s = 4 * s ^ 3 := by simp [coneCutoffDeriv, hs]
    rw [hcd]
    exact hd.congr_of_eventuallyEq hev
  · have hcd0 : coneCutoffDeriv 0 = 0 := by simp [coneCutoffDeriv]
    have hc0 : coneCutoff 0 = 0 := by simp [coneCutoff]
    rw [hcd0, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    have hδ : (0 : ℝ) < min 1 ε := lt_min zero_lt_one hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hh1 : |h| ≤ 1 := le_of_lt (lt_of_lt_of_le hh (min_le_left 1 ε))
    have hhε : |h| ≤ ε := le_of_lt (lt_of_lt_of_le hh (min_le_right 1 ε))
    simp only [zero_add, hc0, sub_zero, smul_zero, Real.norm_eq_abs]
    unfold coneCutoff
    split_ifs with hpos
    · rw [abs_pow]
      have hsq : |h| ^ 2 ≤ 1 := by nlinarith [abs_nonneg h]
      have hprod : |h| ^ 2 * |h| ≤ ε := by nlinarith [abs_nonneg h]
      have hpow4 : |h| ^ 4 = (|h| ^ 2 * |h|) * |h| := by ring
      rw [hpow4]
      nlinarith [abs_nonneg h]
    · rw [abs_zero]
      exact mul_nonneg (le_of_lt hε) (abs_nonneg h)
  · have hev : coneCutoff =ᶠ[𝓝 s] fun _ : ℝ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
      exact coneCutoff_eq_zero_of_le_zero (le_of_lt ht)
    have hcd : coneCutoffDeriv s = 0 := by simp [coneCutoffDeriv, not_lt.mpr (le_of_lt hs)]
    rw [hcd]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_coneCutoff : Continuous coneCutoff :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_coneCutoff s).continuousAt

private lemma continuousOn_boxIntegral3 {a b L : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ↥(Icc a b) × ℝ × ℝ × ℝ => F p.1.1 p.2.1 p.2.2.1 p.2.2.2)) :
    ContinuousOn
      (fun τ => ∫ x₁ in -L..L, ∫ x₂ in -L..L, ∫ x₃ in -L..L, F τ x₁ x₂ x₃)
      (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h3 : Continuous (fun p : (↥(Icc a b) × ℝ) × ℝ =>
      ∫ x₃ in -L..L, F p.1.1.1 p.1.2 p.2 x₃) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (↥(Icc a b) × ℝ) × ℝ) (x₃ : ℝ) => F p.1.1.1 p.1.2 p.2 x₃)
    exact hF.comp (Continuous.prodMk continuous_fst.fst.fst
      (Continuous.prodMk continuous_fst.fst.snd
        (Continuous.prodMk continuous_fst.snd continuous_snd)))
  have h2 : Continuous (fun p : ↥(Icc a b) × ℝ =>
      ∫ x₂ in -L..L, ∫ x₃ in -L..L, F p.1.1 p.2 x₂ x₃) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ↥(Icc a b) × ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, F p.1.1 p.2 x₂ x₃)
    exact h3
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (τ : ↥(Icc a b)) (x₁ : ℝ) => ∫ x₂ in -L..L, ∫ x₃ in -L..L, F τ.1 x₁ x₂ x₃)
  exact h2

private lemma hasDerivAt_intervalIntegral_of_continuousOn {a b A B : ℝ}
    {g g' : ℝ → ℝ → ℝ}
    (hg : Continuous (fun p : ↥(Icc a b) × ℝ => g p.1.1 p.2))
    (hg' : Continuous (fun p : ↥(Icc a b) × ℝ => g' p.1.1 p.2))
    (hderiv : ∀ τ ∈ Ioo a b, ∀ y ∈ uIcc A B, HasDerivAt (fun s => g s y) (g' τ y) τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo a b) :
    HasDerivAt (fun τ => ∫ y in A..B, g τ y) (∫ y in A..B, g' τ₀ y) τ₀ := by
  have hK : IsCompact (Icc a b ×ˢ uIcc A B) := isCompact_Icc.prod isCompact_uIcc
  have hg'_on : ContinuousOn (fun p : ℝ × ℝ => g' p.1 p.2) (Icc a b ×ˢ uIcc A B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hg'.comp (Continuous.prodMk
      (continuous_subtype_val.fst.subtype_mk fun p => p.2.1)
      continuous_subtype_val.snd)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg'_on
  have hs : Ioo a b ∈ 𝓝 τ₀ := isOpen_Ioo.mem_nhds hτ₀
  have hmeas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (g τ) (volume.restrict (uIoc A B)) := by
    filter_upwards [hs] with τ hτ
    have hc : Continuous (g τ) := hg.comp (Continuous.prodMk
      (Continuous.subtype_mk continuous_const fun _ => Set.Ioo_subset_Icc_self hτ) continuous_id)
    exact hc.aestronglyMeasurable
  have hint0 : IntervalIntegrable (g τ₀) volume A B := by
    have hc : Continuous (g τ₀) := hg.comp (Continuous.prodMk
      (Continuous.subtype_mk continuous_const fun _ => Set.Ioo_subset_Icc_self hτ₀) continuous_id)
    exact hc.intervalIntegrable A B
  have hmeas' : AEStronglyMeasurable (g' τ₀) (volume.restrict (uIoc A B)) := by
    have hc : Continuous (g' τ₀) := hg'.comp (Continuous.prodMk
      (Continuous.subtype_mk continuous_const fun _ => Set.Ioo_subset_Icc_self hτ₀) continuous_id)
    exact hc.aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hmeas hint0 hmeas'
    (bound := fun _ => C)
    (Filter.Eventually.of_forall fun y hy τ hτ =>
      hC (τ, y) ⟨Set.Ioo_subset_Icc_self hτ, uIoc_subset_uIcc hy⟩)
    (intervalIntegrable_const)
    (Filter.Eventually.of_forall fun y hy τ hτ =>
      hderiv τ hτ y (uIoc_subset_uIcc hy))).2

private lemma hasDerivAt_boxIntegral3 {a b L : ℝ}
    {F F' : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ↥(Icc a b) × ℝ × ℝ × ℝ => F p.1.1 p.2.1 p.2.2.1 p.2.2.2))
    (hF' : Continuous (fun p : ↥(Icc a b) × ℝ × ℝ × ℝ => F' p.1.1 p.2.1 p.2.2.1 p.2.2.2))
    (hderiv : ∀ τ ∈ Ioo a b, ∀ x₁ x₂ x₃ : ℝ,
      HasDerivAt (fun s => F s x₁ x₂ x₃) (F' τ x₁ x₂ x₃) τ)
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo a b) :
    HasDerivAt
      (fun τ => ∫ x₁ in -L..L, ∫ x₂ in -L..L, ∫ x₃ in -L..L, F τ x₁ x₂ x₃)
      (∫ x₁ in -L..L, ∫ x₂ in -L..L, ∫ x₃ in -L..L, F' τ₀ x₁ x₂ x₃) τ₀ := by
  have hcF3 : Continuous (fun p : (↥(Icc a b) × ℝ) × ℝ =>
      ∫ x₃ in -L..L, F p.1.1.1 p.1.2 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (↥(Icc a b) × ℝ) × ℝ) (x₃ : ℝ) => F p.1.1.1 p.1.2 p.2 x₃)
      (hF.comp (Continuous.prodMk continuous_fst.fst.fst
        (Continuous.prodMk continuous_fst.fst.snd
          (Continuous.prodMk continuous_fst.snd continuous_snd)))) (-L) L
  have hcF'3 : Continuous (fun p : (↥(Icc a b) × ℝ) × ℝ =>
      ∫ x₃ in -L..L, F' p.1.1.1 p.1.2 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (↥(Icc a b) × ℝ) × ℝ) (x₃ : ℝ) => F' p.1.1.1 p.1.2 p.2 x₃)
      (hF'.comp (Continuous.prodMk continuous_fst.fst.fst
        (Continuous.prodMk continuous_fst.fst.snd
          (Continuous.prodMk continuous_fst.snd continuous_snd)))) (-L) L
  have hcF2 : Continuous (fun p : ↥(Icc a b) × ℝ =>
      ∫ x₂ in -L..L, ∫ x₃ in -L..L, F p.1.1 p.2 x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ↥(Icc a b) × ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, F p.1.1 p.2 x₂ x₃) hcF3 (-L) L
  have hcF'2 : Continuous (fun p : ↥(Icc a b) × ℝ =>
      ∫ x₂ in -L..L, ∫ x₃ in -L..L, F' p.1.1 p.2 x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ↥(Icc a b) × ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, F' p.1.1 p.2 x₂ x₃) hcF'3 (-L) L
  have hd3 : ∀ τ ∈ Ioo a b, ∀ x₁ x₂ : ℝ,
      HasDerivAt (fun s => ∫ x₃ in -L..L, F s x₁ x₂ x₃)
        (∫ x₃ in -L..L, F' τ x₁ x₂ x₃) τ := by
    intro τ hτ x₁ x₂
    exact hasDerivAt_intervalIntegral_of_continuousOn
      (hg := hF.comp (Continuous.prodMk continuous_fst
        (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_snd))))
      (hg' := hF'.comp (Continuous.prodMk continuous_fst
        (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_snd))))
      (fun s hs x₃ _ => hderiv s hs x₁ x₂ x₃) hτ
  have hd2 : ∀ τ ∈ Ioo a b, ∀ x₁ : ℝ,
      HasDerivAt (fun s => ∫ x₂ in -L..L, ∫ x₃ in -L..L, F s x₁ x₂ x₃)
        (∫ x₂ in -L..L, ∫ x₃ in -L..L, F' τ x₁ x₂ x₃) τ := by
    intro τ hτ x₁
    exact hasDerivAt_intervalIntegral_of_continuousOn
      (hg := hcF3.comp (Continuous.prodMk
        (Continuous.prodMk continuous_fst continuous_const) continuous_snd))
      (hg' := hcF'3.comp (Continuous.prodMk
        (Continuous.prodMk continuous_fst continuous_const) continuous_snd))
      (fun s hs x₂ _ => hd3 s hs x₁ x₂) hτ
  exact hasDerivAt_intervalIntegral_of_continuousOn hcF2 hcF'2
    (fun s hs x₁ _ => hd2 s hs x₁) hτ₀

private lemma eq_zero_of_intervalIntegral_eq_zero_of_continuous_nonneg
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f)
    (hnn : ∀ t ∈ Icc a b, 0 ≤ f t) (hint : ∫ t in a..b, f t = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (f t₀ / 2) (half_pos hpos)
  let c' := max a (t₀ - δ / 2)
  let d' := min b (t₀ + δ / 2)
  have hac' : a ≤ c' := le_max_left _ _
  have hd'b : d' ≤ b := min_le_left _ _
  have hc'd' : c' < d' := by
    simp only [c', d', lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : ∀ t ∈ Icc c' d', f t₀ / 2 ≤ f t := by
    intro t ht
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t₀ - δ / 2 ≤ t := (le_max_right a (t₀ - δ / 2)).trans ht.1
      have h2 : t ≤ t₀ + δ / 2 := ht.2.trans (min_le_right b (t₀ + δ / 2))
      constructor <;> linarith
    have hlt := hδ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hi_ac : 0 ≤ ∫ t in a..c', f t :=
    intervalIntegral.integral_nonneg hac' fun t ht =>
      hnn t ⟨ht.1, ht.2.trans (hc'd'.le.trans hd'b)⟩
  have hi_db : 0 ≤ ∫ t in d'..b, f t :=
    intervalIntegral.integral_nonneg hd'b fun t ht =>
      hnn t ⟨(hac'.trans hc'd'.le).trans ht.1, ht.2⟩
  have hi_cd : (d' - c') * (f t₀ / 2) ≤ ∫ t in c'..d', f t := by
    calc (d' - c') * (f t₀ / 2)
        = ∫ _ in c'..d', (f t₀ / 2) := by simp [intervalIntegral.integral_const]; ring
      _ ≤ ∫ t in c'..d', f t :=
          intervalIntegral.integral_mono_on hc'd'.le
            intervalIntegrable_const (hf.intervalIntegrable _ _) hsub
  have hsplit : ∫ t in a..b, f t =
      (∫ t in a..c', f t) + (∫ t in c'..d', f t) + (∫ t in d'..b, f t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable a d') (hf.intervalIntegrable d' b),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable a c') (hf.intervalIntegrable c' d')]
  have hpos_mid : 0 < (d' - c') * (f t₀ / 2) :=
    mul_pos (sub_pos.mpr hc'd') (half_pos hpos)
  linarith

private lemma boxIntegral3_spatial_deriv_eq_zero {L : ℝ}
    {P P' : ℝ → ℝ → ℝ → ℝ}
    (hP : Continuous (fun p : ℝ × ℝ × ℝ => P p.1 p.2.1 p.2.2))
    (hP' : Continuous (fun p : ℝ × ℝ × ℝ => P' p.1 p.2.1 p.2.2))
    (i : Fin 3)
    (hderiv :
      (i = 0 → ∀ x₁ x₂ x₃ : ℝ, HasDerivAt (fun s => P s x₂ x₃) (P' x₁ x₂ x₃) x₁) ∧
      (i = 1 → ∀ x₁ x₂ x₃ : ℝ, HasDerivAt (fun s => P x₁ s x₃) (P' x₁ x₂ x₃) x₂) ∧
      (i = 2 → ∀ x₁ x₂ x₃ : ℝ, HasDerivAt (fun s => P x₁ x₂ s) (P' x₁ x₂ x₃) x₃))
    (hbdry :
      (i = 0 → ∀ x₂ x₃ : ℝ, P L x₂ x₃ = 0 ∧ P (-L) x₂ x₃ = 0) ∧
      (i = 1 → ∀ x₁ x₃ : ℝ, P x₁ L x₃ = 0 ∧ P x₁ (-L) x₃ = 0) ∧
      (i = 2 → ∀ x₁ x₂ : ℝ, P x₁ x₂ L = 0 ∧ P x₁ x₂ (-L) = 0)) :
    (∫ x₁ in -L..L, ∫ x₂ in -L..L, ∫ x₃ in -L..L, P' x₁ x₂ x₃) = 0 := by
  fin_cases i
  · have hc3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, P p.1 p.2 x₃) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => P p.1 p.2 x₃)
        (hP.comp (Continuous.prodMk continuous_fst.fst
          (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
    have hc'3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, P' p.1 p.2 x₃) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => P' p.1 p.2 x₃)
        (hP'.comp (Continuous.prodMk continuous_fst.fst
          (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
    have hc'2 : Continuous (fun x₁ : ℝ => ∫ x₂ in -L..L, ∫ x₃ in -L..L, P' x₁ x₂ x₃) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x₁ : ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, P' x₁ x₂ x₃) hc'3 (-L) L
    have hd : ∀ x₁ : ℝ,
        HasDerivAt (fun s => ∫ x₂ in -L..L, ∫ x₃ in -L..L, P s x₂ x₃)
          (∫ x₂ in -L..L, ∫ x₃ in -L..L, P' x₁ x₂ x₃) x₁ := by
      intro x₁
      have hd3 : ∀ s ∈ Ioo (x₁ - 1) (x₁ + 1), ∀ x₂ : ℝ,
          HasDerivAt (fun u => ∫ x₃ in -L..L, P u x₂ x₃)
            (∫ x₃ in -L..L, P' s x₂ x₃) s := by
        intro s hs x₂
        exact hasDerivAt_intervalIntegral_of_continuousOn (a := x₁ - 1) (b := x₁ + 1)
          (g := fun u x₃ => P u x₂ x₃) (g' := fun u x₃ => P' u x₂ x₃)
          (hg := hP.comp (Continuous.prodMk continuous_fst.subtype_val
            (Continuous.prodMk continuous_const continuous_snd)))
          (hg' := hP'.comp (Continuous.prodMk continuous_fst.subtype_val
            (Continuous.prodMk continuous_const continuous_snd)))
          (fun u _ x₃ _ => hderiv.1 rfl u x₂ x₃) hs
      exact hasDerivAt_intervalIntegral_of_continuousOn (a := x₁ - 1) (b := x₁ + 1)
        (g := fun u x₂ => ∫ x₃ in -L..L, P u x₂ x₃)
        (g' := fun u x₂ => ∫ x₃ in -L..L, P' u x₂ x₃)
        (hg := hc3.comp (Continuous.prodMk continuous_fst.subtype_val continuous_snd))
        (hg' := hc'3.comp (Continuous.prodMk continuous_fst.subtype_val continuous_snd))
        (fun s hs x₂ _ => hd3 s hs x₂) ⟨by linarith, by linarith⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x₁ _ => hd x₁)
          (hc'2.intervalIntegrable _ _)]
    simp [(hbdry.1 rfl _ _).1, (hbdry.1 rfl _ _).2]
  · have hc3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, P p.1 p.2 x₃) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => P p.1 p.2 x₃)
        (hP.comp (Continuous.prodMk continuous_fst.fst
          (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
    have hc'3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, P' p.1 p.2 x₃) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => P' p.1 p.2 x₃)
        (hP'.comp (Continuous.prodMk continuous_fst.fst
          (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
    have hinner : ∀ x₁ : ℝ, (∫ x₂ in -L..L, ∫ x₃ in -L..L, P' x₁ x₂ x₃) = 0 := by
      intro x₁
      have hd : ∀ x₂ : ℝ,
          HasDerivAt (fun s => ∫ x₃ in -L..L, P x₁ s x₃)
            (∫ x₃ in -L..L, P' x₁ x₂ x₃) x₂ := by
        intro x₂
        exact hasDerivAt_intervalIntegral_of_continuousOn (a := x₂ - 1) (b := x₂ + 1)
          (g := fun u x₃ => P x₁ u x₃) (g' := fun u x₃ => P' x₁ u x₃)
          (hg := hP.comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_fst.subtype_val continuous_snd)))
          (hg' := hP'.comp (Continuous.prodMk continuous_const
            (Continuous.prodMk continuous_fst.subtype_val continuous_snd)))
          (fun u _ x₃ _ => hderiv.2.1 rfl x₁ u x₃) ⟨by linarith, by linarith⟩
      have hc'2 : Continuous (fun x₂ : ℝ => ∫ x₃ in -L..L, P' x₁ x₂ x₃) :=
        hc'3.comp (Continuous.prodMk continuous_const continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x₂ _ => hd x₂)
            (hc'2.intervalIntegrable _ _)]
      simp [(hbdry.2.1 rfl _ _).1, (hbdry.2.1 rfl _ _).2]
    simp [hinner]
  · have hinner : ∀ x₁ x₂ : ℝ, (∫ x₃ in -L..L, P' x₁ x₂ x₃) = 0 := by
      intro x₁ x₂
      have hc' : Continuous (fun x₃ : ℝ => P' x₁ x₂ x₃) :=
        hP'.comp (Continuous.prodMk continuous_const
          (Continuous.prodMk continuous_const continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x₃ _ => hderiv.2.2 rfl x₁ x₂ x₃) (hc'.intervalIntegrable _ _)]
      simp [(hbdry.2.2 rfl _ _).1, (hbdry.2.2 rfl _ _).2]
    simp [hinner]

/-! #### 4C. Pointwise wave-energy divergence identity, cone coercivity, and polynomial Lipschitz bounds -/

private def waveEnergyDensity4
    (B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (u : SpacetimePt4 → ℝ) (q : SpacetimePt4) : ℝ :=
  -B q 0 0 * (pderivE4 0 u q) ^ 2 +
    (∑ i : Fin 3, ∑ j : Fin 3,
      B q i.succ j.succ * pderivE4 i.succ u q * pderivE4 j.succ u q) +
    (u q) ^ 2

private def waveSpatialFlux4
    (B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (u : SpacetimePt4 → ℝ) (i : Fin 3) (q : SpacetimePt4) : ℝ :=
  -2 * B q 0 i.succ * (pderivE4 0 u q) ^ 2 -
    2 * ∑ j : Fin 3, B q i.succ j.succ * pderivE4 0 u q * pderivE4 j.succ u q

private def waveEnergyRemainder4
    (B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ)
    (u : SpacetimePt4 → ℝ) (q : SpacetimePt4) : ℝ :=
  -pderivE4 0 (fun r => B r 0 0) q * (pderivE4 0 u q) ^ 2 -
    2 * (∑ i : Fin 3, pderivE4 i.succ (fun r => B r 0 i.succ) q) * (pderivE4 0 u q) ^ 2 +
    (∑ i : Fin 3, ∑ j : Fin 3,
      pderivE4 0 (fun r => B r i.succ j.succ) q *
        pderivE4 i.succ u q * pderivE4 j.succ u q) -
    2 * (∑ i : Fin 3, ∑ j : Fin 3,
      pderivE4 i.succ (fun r => B r i.succ j.succ) q *
        pderivE4 0 u q * pderivE4 j.succ u q) +
    2 * u q * pderivE4 0 u q

private lemma pderivE4_sq {f : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (hf : DifferentiableAt ℝ f q) (α : Fin 4) :
    pderivE4 α (fun r => (f r) ^ 2) q = 2 * f q * pderivE4 α f q := by
  have hfn : (fun r => (f r) ^ 2) = fun r => f r * f r := by ext r; ring
  rw [hfn, pderivE4_mul hf hf α]
  ring

private lemma pderivE4_neg {f : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (hf : DifferentiableAt ℝ f q) (α : Fin 4) :
    pderivE4 α (fun r => -f r) q = -pderivE4 α f q := by
  have hfn : (fun r => -f r) = fun r => (-1 : ℝ) * f r := by ext r; ring
  rw [hfn, pderivE4_const_mul hf (-1) α]
  ring

private lemma pderivE4_waveEnergy_add_spatial_flux
    {B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ} {u : SpacetimePt4 → ℝ} {q : SpacetimePt4}
    (hB_symm : (B q).IsSymm)
    (hB_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun r => B r α β) q)
    (hu : ContDiffAt ℝ 2 u q) :
    pderivE4 0 (waveEnergyDensity4 B u) q +
      ∑ i : Fin 3, pderivE4 i.succ (waveSpatialFlux4 B u i) q =
    -2 * pderivE4 0 u q *
      (∑ α : Fin 4, ∑ β : Fin 4, B q α β * pderivE4 α (pderivE4 β u) q) +
      waveEnergyRemainder4 B u q := by
  have hu_diff : DifferentiableAt ℝ u q := hu.differentiableAt (by norm_num)
  have hdu_diff : ∀ α : Fin 4, DifferentiableAt ℝ (pderivE4 α u) q := by
    intro α
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ u) q := hu.fderiv_right (by norm_num)
    change DifferentiableAt ℝ
      (fun r => (ContinuousLinearMap.apply ℝ ℝ (basisE4 α)) (fderiv ℝ u r)) q
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).differentiableAt).comp q
      (hdf.differentiableAt one_ne_zero)
  have hcomm : ∀ α β : Fin 4, pderivE4 α (pderivE4 β u) q = pderivE4 β (pderivE4 α u) q :=
    fun α β => pderivE4_comm hu α β
  have hsymm : ∀ α β : Fin 4, B q β α = B q α β :=
    fun α β => congr_fun (congr_fun hB_symm α) β
  have he_eq :
      pderivE4 0 (waveEnergyDensity4 B u) q =
        (-pderivE4 0 (fun r => B r 0 0) q * (pderivE4 0 u q) ^ 2 -
          B q 0 0 * (2 * pderivE4 0 u q * pderivE4 0 (pderivE4 0 u) q)) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((pderivE4 0 (fun r => B r i.succ j.succ) q * pderivE4 i.succ u q +
            B q i.succ j.succ * pderivE4 0 (pderivE4 i.succ u) q) *
              pderivE4 j.succ u q +
            (B q i.succ j.succ * pderivE4 i.succ u q) *
              pderivE4 0 (pderivE4 j.succ u) q)) +
        2 * u q * pderivE4 0 u q := by
    unfold waveEnergyDensity4
    have hd1 : DifferentiableAt ℝ (fun r => -B r 0 0 * (pderivE4 0 u r) ^ 2) q :=
      (hB_diff 0 0).fun_neg.fun_mul ((hdu_diff 0).fun_pow 2)
    have hd2 : DifferentiableAt ℝ (fun r => ∑ i : Fin 3, ∑ j : Fin 3,
        B r i.succ j.succ * pderivE4 i.succ u r * pderivE4 j.succ u r) q :=
      DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
        ((hB_diff _ _).fun_mul (hdu_diff _)).fun_mul (hdu_diff _)
    have hd3 : DifferentiableAt ℝ (fun r => (u r) ^ 2) q := hu_diff.fun_pow 2
    rw [pderivE4_add (hd1.fun_add hd2) hd3 0, pderivE4_add hd1 hd2 0,
        pderivE4_sq hu_diff 0,
        pderivE4_mul (hB_diff 0 0).fun_neg ((hdu_diff 0).fun_pow 2) 0,
        pderivE4_neg (hB_diff 0 0) 0, pderivE4_sq (hdu_diff 0) 0,
        pderivE4_sum Finset.univ (fun i _ => DifferentiableAt.fun_sum fun j _ =>
          ((hB_diff _ _).fun_mul (hdu_diff _)).fun_mul (hdu_diff _)) 0]
    simp_rw [pderivE4_sum Finset.univ (fun j _ =>
      ((hB_diff _ _).fun_mul (hdu_diff _)).fun_mul (hdu_diff _)) 0]
    simp_rw [pderivE4_mul ((hB_diff _ _).fun_mul (hdu_diff _)) (hdu_diff _) 0,
             pderivE4_mul (hB_diff _ _) (hdu_diff _) 0]
    ring
  have hP_eq : ∀ i : Fin 3,
      pderivE4 i.succ (waveSpatialFlux4 B u i) q =
        ((-2 * pderivE4 i.succ (fun r => B r 0 i.succ) q) * (pderivE4 0 u q) ^ 2 +
          (-2 * B q 0 i.succ) * (2 * pderivE4 0 u q * pderivE4 i.succ (pderivE4 0 u) q)) -
        2 * ∑ j : Fin 3,
          ((pderivE4 i.succ (fun r => B r i.succ j.succ) q * pderivE4 0 u q +
            B q i.succ j.succ * pderivE4 i.succ (pderivE4 0 u) q) *
              pderivE4 j.succ u q +
            (B q i.succ j.succ * pderivE4 0 u q) *
              pderivE4 i.succ (pderivE4 j.succ u) q) := by
    intro i
    unfold waveSpatialFlux4
    have hd1 : DifferentiableAt ℝ (fun r => -2 * B r 0 i.succ * (pderivE4 0 u r) ^ 2) q :=
      ((hB_diff 0 i.succ).const_mul (-2)).fun_mul ((hdu_diff 0).fun_pow 2)
    have hd_sum : DifferentiableAt ℝ (fun r => ∑ j : Fin 3,
        B r i.succ j.succ * pderivE4 0 u r * pderivE4 j.succ u r) q :=
      DifferentiableAt.fun_sum fun j _ =>
        ((hB_diff i.succ j.succ).fun_mul (hdu_diff 0)).fun_mul (hdu_diff j.succ)
    rw [pderivE4_sub hd1 (hd_sum.const_mul 2) i.succ,
        pderivE4_mul ((hB_diff 0 i.succ).const_mul (-2)) ((hdu_diff 0).fun_pow 2) i.succ,
        pderivE4_const_mul (hB_diff 0 i.succ) (-2) i.succ,
        pderivE4_sq (hdu_diff 0) i.succ,
        pderivE4_const_mul hd_sum 2 i.succ,
        pderivE4_sum Finset.univ (fun j _ =>
          ((hB_diff i.succ j.succ).fun_mul (hdu_diff 0)).fun_mul (hdu_diff j.succ)) i.succ]
    simp_rw [pderivE4_mul ((hB_diff i.succ _).fun_mul (hdu_diff 0)) (hdu_diff _) i.succ,
             pderivE4_mul (hB_diff i.succ _) (hdu_diff 0) i.succ]
  rw [he_eq]
  simp_rw [hP_eq]
  unfold waveEnergyRemainder4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [hs2]
  rw [hcomm 1 0, hcomm 2 0, hcomm 3 0,
      hcomm 2 1, hcomm 3 1, hcomm 3 2,
      hsymm 1 0, hsymm 2 0, hsymm 3 0,
      hsymm 2 1, hsymm 3 1, hsymm 3 2]
  ring

private lemma waveEnergy_coercive_and_cone_flux_algebraic
    {d0 d1 d3 m₀ μ_cone ε_B v η u0 a0 a1 a2 a3 : ℝ}
    {B B₀ : Matrix (Fin 4) (Fin 4) ℝ} {ξ : Fin 3 → ℝ}
    (hm₀_pos : 0 < m₀) (hμ_pos : 0 < μ_cone) (hεB_pos : 0 < ε_B)
    (hη : 0 < η) (hv_pos : 0 < v) (hv_ge_η : η ≤ v) (hv_le : v ≤ 1 + η)
    (hm₀_le_1 : m₀ ≤ 1) (hm₀_le_d3 : m₀ ≤ d3) (hd3_le_d1 : d3 ≤ d1) (hd1_le_d0 : d1 ≤ d0)
    (hμ_le1 : μ_cone ≤ η * m₀) (hμ_le2 : μ_cone ≤ (η ^ 2 / (1 + η)) * m₀)
    (hεB_le : ε_B ≤ m₀ / 6) (hεB_cone_le : ε_B ≤ μ_cone / (2 * (16 + 4 * η)))
    (hexp_prod : d1 * (1 + η) ^ 2 ≤ d0 * v ^ 2)
    (hB₀_00 : B₀ 0 0 = -d0) (hB₀_11 : B₀ 1 1 = d1) (hB₀_22 : B₀ 2 2 = d1) (hB₀_33 : B₀ 3 3 = d3)
    (hB₀_off : ∀ α β : Fin 4, α ≠ β → B₀ α β = 0)
    (habs_entry : ∀ α β : Fin 4, |B α β - B₀ α β| ≤ ε_B)
    (hξ : (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 ≤ 1) :
    let E_B : ℝ := -B 0 0 * a0 ^ 2 +
      ((B 1 1 * a1 * a1 + B 1 2 * a1 * a2 + B 1 3 * a1 * a3) +
       (B 2 1 * a2 * a1 + B 2 2 * a2 * a2 + B 2 3 * a2 * a3) +
       (B 3 1 * a3 * a1 + B 3 2 * a3 * a2 + B 3 3 * a3 * a3)) + u0 ^ 2
    let P_B : ℝ :=
      ξ 0 * (-2 * B 0 1 * a0 ^ 2 - 2 * (B 1 1 * a0 * a1 + B 1 2 * a0 * a2 + B 1 3 * a0 * a3)) +
      ξ 1 * (-2 * B 0 2 * a0 ^ 2 - 2 * (B 2 1 * a0 * a1 + B 2 2 * a0 * a2 + B 2 3 * a0 * a3)) +
      ξ 2 * (-2 * B 0 3 * a0 ^ 2 - 2 * (B 3 1 * a0 * a1 + B 3 2 * a0 * a2 + B 3 3 * a0 * a3))
    (m₀ / 2) * (u0 ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) ≤ E_B ∧
      0 ≤ v * E_B + P_B := by
  intro E_B P_B
  have hd3_pos : 0 < d3 := lt_of_lt_of_le hm₀_pos hm₀_le_d3
  have hd1_pos : 0 < d1 := lt_of_lt_of_le hd3_pos hd3_le_d1
  have hm₀_le_d1 : m₀ ≤ d1 := hm₀_le_d3.trans hd3_le_d1
  have hm₀_le_d0 : m₀ ≤ d0 := hm₀_le_d1.trans hd1_le_d0
  let E_B₀ : ℝ := -B₀ 0 0 * a0 ^ 2 +
    ((B₀ 1 1 * a1 * a1 + B₀ 1 2 * a1 * a2 + B₀ 1 3 * a1 * a3) +
     (B₀ 2 1 * a2 * a1 + B₀ 2 2 * a2 * a2 + B₀ 2 3 * a2 * a3) +
     (B₀ 3 1 * a3 * a1 + B₀ 3 2 * a3 * a2 + B₀ 3 3 * a3 * a3)) + u0 ^ 2
  let P_B₀ : ℝ :=
    ξ 0 * (-2 * B₀ 0 1 * a0 ^ 2 - 2 * (B₀ 1 1 * a0 * a1 + B₀ 1 2 * a0 * a2 + B₀ 1 3 * a0 * a3)) +
    ξ 1 * (-2 * B₀ 0 2 * a0 ^ 2 - 2 * (B₀ 2 1 * a0 * a1 + B₀ 2 2 * a0 * a2 + B₀ 2 3 * a0 * a3)) +
    ξ 2 * (-2 * B₀ 0 3 * a0 ^ 2 - 2 * (B₀ 3 1 * a0 * a1 + B₀ 3 2 * a0 * a2 + B₀ 3 3 * a0 * a3))
  have hE0 : E_B₀ = d0 * a0 ^ 2 + d1 * a1 ^ 2 + d1 * a2 ^ 2 + d3 * a3 ^ 2 + u0 ^ 2 := by
    dsimp only [E_B₀]
    rw [hB₀_00, hB₀_11, hB₀_22, hB₀_33,
        hB₀_off 1 2 (by decide), hB₀_off 1 3 (by decide),
        hB₀_off 2 1 (by decide), hB₀_off 2 3 (by decide),
        hB₀_off 3 1 (by decide), hB₀_off 3 2 (by decide)]
    ring
  have hE_base : m₀ * (u0 ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) ≤ E_B₀ := by
    rw [hE0]
    have h0 := mul_le_mul_of_nonneg_right hm₀_le_d0 (sq_nonneg a0)
    have h1 := mul_le_mul_of_nonneg_right hm₀_le_d1 (sq_nonneg a1)
    have h2 := mul_le_mul_of_nonneg_right hm₀_le_d1 (sq_nonneg a2)
    have h3 := mul_le_mul_of_nonneg_right hm₀_le_d3 (sq_nonneg a3)
    have hu_le := mul_le_mul_of_nonneg_right hm₀_le_1 (sq_nonneg u0)
    linarith
  have hterm_bd : ∀ (d x y : ℝ), |d| ≤ ε_B → |d * x * y| ≤ (ε_B / 2) * (x ^ 2 + y ^ 2) := by
    intro d x y hd
    have hxy : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
      rw [abs_mul]
      have h0 : 0 ≤ x ^ 2 + y ^ 2 - 2 * (|x| * |y|) := by
        calc (0 : ℝ) ≤ (|x| - |y|) ^ 2 := sq_nonneg _
          _ = |x| ^ 2 + |y| ^ 2 - 2 * (|x| * |y|) := by ring
          _ = x ^ 2 + y ^ 2 - 2 * (|x| * |y|) := by rw [sq_abs, sq_abs]
      linarith
    calc |d * x * y| = |d| * |x * y| := by rw [mul_assoc, abs_mul]
      _ ≤ ε_B * ((x ^ 2 + y ^ 2) / 2) :=
          mul_le_mul hd hxy (abs_nonneg _) (le_of_lt hεB_pos)
      _ = (ε_B / 2) * (x ^ 2 + y ^ 2) := by ring
  have hEdiff : |E_B - E_B₀| ≤ 3 * ε_B * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    have hsub_eq : E_B - E_B₀ =
          -(B 0 0 - B₀ 0 0) * a0 * a0 +
          ((B 1 1 - B₀ 1 1) * a1 * a1 + (B 1 2 - B₀ 1 2) * a1 * a2 + (B 1 3 - B₀ 1 3) * a1 * a3 +
           (B 2 1 - B₀ 2 1) * a2 * a1 + (B 2 2 - B₀ 2 2) * a2 * a2 + (B 2 3 - B₀ 2 3) * a2 * a3 +
           (B 3 1 - B₀ 3 1) * a3 * a1 + (B 3 2 - B₀ 3 2) * a3 * a2 + (B 3 3 - B₀ 3 3) * a3 * a3) := by
      dsimp only [E_B, E_B₀]; ring
    rw [hsub_eq]
    have hb00 := hterm_bd (-(B 0 0 - B₀ 0 0)) a0 a0 (by simpa only [abs_neg] using habs_entry 0 0)
    have hb11 := hterm_bd (B 1 1 - B₀ 1 1) a1 a1 (habs_entry 1 1)
    have hb12 := hterm_bd (B 1 2 - B₀ 1 2) a1 a2 (habs_entry 1 2)
    have hb13 := hterm_bd (B 1 3 - B₀ 1 3) a1 a3 (habs_entry 1 3)
    have hb21 := hterm_bd (B 2 1 - B₀ 2 1) a2 a1 (habs_entry 2 1)
    have hb22 := hterm_bd (B 2 2 - B₀ 2 2) a2 a2 (habs_entry 2 2)
    have hb23 := hterm_bd (B 2 3 - B₀ 2 3) a2 a3 (habs_entry 2 3)
    have hb31 := hterm_bd (B 3 1 - B₀ 3 1) a3 a1 (habs_entry 3 1)
    have hb32 := hterm_bd (B 3 2 - B₀ 3 2) a3 a2 (habs_entry 3 2)
    have hb33 := hterm_bd (B 3 3 - B₀ 3 3) a3 a3 (habs_entry 3 3)
    have htri : ∀ (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : ℝ),
        |t0 + (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9)| ≤
          |t0| + |t1| + |t2| + |t3| + |t4| + |t5| + |t6| + |t7| + |t8| + |t9| := by
      intro t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
      linarith [abs_add_le t0 (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9),
        abs_add_le (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8) t9,
        abs_add_le (t1 + t2 + t3 + t4 + t5 + t6 + t7) t8,
        abs_add_le (t1 + t2 + t3 + t4 + t5 + t6) t7,
        abs_add_le (t1 + t2 + t3 + t4 + t5) t6,
        abs_add_le (t1 + t2 + t3 + t4) t5,
        abs_add_le (t1 + t2 + t3) t4,
        abs_add_le (t1 + t2) t3,
        abs_add_le t1 t2]
    have hεa0 : 0 ≤ ε_B * a0 ^ 2 := mul_nonneg (le_of_lt hεB_pos) (sq_nonneg a0)
    linarith [htri (-(B 0 0 - B₀ 0 0) * a0 * a0)
      ((B 1 1 - B₀ 1 1) * a1 * a1) ((B 1 2 - B₀ 1 2) * a1 * a2) ((B 1 3 - B₀ 1 3) * a1 * a3)
      ((B 2 1 - B₀ 2 1) * a2 * a1) ((B 2 2 - B₀ 2 2) * a2 * a2) ((B 2 3 - B₀ 2 3) * a2 * a3)
      ((B 3 1 - B₀ 3 1) * a3 * a1) ((B 3 2 - B₀ 3 2) * a3 * a2) ((B 3 3 - B₀ 3 3) * a3 * a3)]
  have hcoerc : (m₀ / 2) * (u0 ^ 2 + (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) ≤ E_B := by
    have hlow := (abs_le.mp hEdiff).1
    have hε_mul := mul_le_mul_of_nonneg_right hεB_le
      (show 0 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 by positivity)
    have hm_u : 0 ≤ m₀ * u0 ^ 2 := mul_nonneg (le_of_lt hm₀_pos) (sq_nonneg _)
    linarith
  refine ⟨hcoerc, ?_⟩
  have hcs_elem : ∀ (x a : ℝ),
      (η / (1 + η)) * v * a ^ 2 - ((1 + η) / v) * x ^ 2 * a0 ^ 2 ≤ v * a ^ 2 - 2 * x * a0 * a := by
    intro x a
    have hden_pos : 0 < (1 + η) * v := by positivity
    have hsq : 0 ≤ ((1 + η) * x * a0 - v * a) ^ 2 := sq_nonneg _
    rw [← sub_nonneg]
    have hEq : (v * a ^ 2 - 2 * x * a0 * a) -
        ((η / (1 + η)) * v * a ^ 2 - ((1 + η) / v) * x ^ 2 * a0 ^ 2) =
        ((1 + η) * x * a0 - v * a) ^ 2 / ((1 + η) * v) := by
      field_simp [ne_of_gt hden_pos, ne_of_gt hv_pos, show (1 + η : ℝ) ≠ 0 by linarith]
      ring
    rw [hEq]
    exact div_nonneg hsq (le_of_lt hden_pos)
  have hQ0_eq :
      v * E_B₀ + P_B₀ =
      v * u0 ^ 2 + v * d0 * a0 ^ 2 +
        d1 * (v * a1 ^ 2 - 2 * ξ 0 * a0 * a1) +
        d1 * (v * a2 ^ 2 - 2 * ξ 1 * a0 * a2) +
        d3 * (v * a3 ^ 2 - 2 * ξ 2 * a0 * a3) := by
    rw [hE0]
    dsimp only [P_B₀]
    rw [hB₀_off 0 1 (by decide), hB₀_off 0 2 (by decide), hB₀_off 0 3 (by decide),
        hB₀_11, hB₀_22, hB₀_33,
        hB₀_off 1 2 (by decide), hB₀_off 1 3 (by decide),
        hB₀_off 2 1 (by decide), hB₀_off 2 3 (by decide),
        hB₀_off 3 1 (by decide), hB₀_off 3 2 (by decide)]
    ring
  have hQ0_low : μ_cone * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) ≤ v * E_B₀ + P_B₀ := by
    rw [hQ0_eq]
    have hc1 := mul_le_mul_of_nonneg_left (hcs_elem (ξ 0) a1) (le_of_lt hd1_pos)
    have hc2 := mul_le_mul_of_nonneg_left (hcs_elem (ξ 1) a2) (le_of_lt hd1_pos)
    have hc3 := mul_le_mul_of_nonneg_left (hcs_elem (ξ 2) a3) (le_of_lt hd3_pos)
    have hd3_xi : d3 * (((1 + η) / v) * (ξ 2) ^ 2 * a0 ^ 2) ≤
        d1 * (((1 + η) / v) * (ξ 2) ^ 2 * a0 ^ 2) :=
      mul_le_mul_of_nonneg_right hd3_le_d1 (by positivity)
    have ha0_coef : η * m₀ ≤
        v * d0 - d1 * ((1 + η) / v) * ((ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2) := by
      have hxi_term : d1 * ((1 + η) / v) * ((ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2) ≤
          d1 * ((1 + η) / v) * 1 :=
        mul_le_mul_of_nonneg_left hξ (by positivity)
      have hnum : d1 * (η * (1 + η)) / v ≤ v * d0 - d1 * ((1 + η) / v) * 1 := by
        rw [← sub_nonneg]
        have hEq : (v * d0 - d1 * ((1 + η) / v) * 1) - d1 * (η * (1 + η)) / v =
            (d0 * v ^ 2 - d1 * (1 + η) ^ 2) / v := by
          field_simp [ne_of_gt hv_pos]; ring
        rw [hEq]
        exact div_nonneg (by linarith) (le_of_lt hv_pos)
      have hm_low : η * m₀ ≤ d1 * (η * (1 + η)) / v := by
        rw [le_div_iff₀ hv_pos]
        have h1 : (η * m₀) * v ≤ (η * m₀) * (1 + η) :=
          mul_le_mul_of_nonneg_left hv_le (by positivity)
        have h2 : (η * m₀) * (1 + η) ≤ d1 * (η * (1 + η)) := by
          have : m₀ * (η * (1 + η)) ≤ d1 * (η * (1 + η)) :=
            mul_le_mul_of_nonneg_right hm₀_le_d1 (by positivity)
          linarith
        linarith
      linarith
    have hsp_coef : ∀ (d : ℝ), m₀ ≤ d →
        μ_cone ≤ d * ((η / (1 + η)) * v) := by
      intro d hd
      have h1 : (η ^ 2 / (1 + η)) * m₀ ≤ m₀ * ((η / (1 + η)) * v) := by
        have hv_mul : η * (η / (1 + η)) ≤ v * (η / (1 + η)) :=
          mul_le_mul_of_nonneg_right hv_ge_η (by positivity)
        have hrew_η : η ^ 2 / (1 + η) = η * (η / (1 + η)) := by ring
        rw [hrew_η]
        exact (mul_le_mul_of_nonneg_right hv_mul (le_of_lt hm₀_pos)).trans_eq (by ring)
      have h2 : m₀ * ((η / (1 + η)) * v) ≤ d * ((η / (1 + η)) * v) :=
        mul_le_mul_of_nonneg_right hd (by positivity)
      exact hμ_le2.trans (h1.trans h2)
    have hs1 := mul_le_mul_of_nonneg_right (hsp_coef d1 hm₀_le_d1) (sq_nonneg a1)
    have hs2 := mul_le_mul_of_nonneg_right (hsp_coef d1 hm₀_le_d1) (sq_nonneg a2)
    have hs3 := mul_le_mul_of_nonneg_right (hsp_coef d3 hm₀_le_d3) (sq_nonneg a3)
    have hs0 := mul_le_mul_of_nonneg_right (hμ_le1.trans ha0_coef) (sq_nonneg a0)
    have huv : 0 ≤ v * u0 ^ 2 := mul_nonneg (le_of_lt hv_pos) (sq_nonneg _)
    linarith
  have hsq_abs1 : ∀ {z : ℝ}, z ^ 2 ≤ 1 → |z| ≤ 1 := fun hz => by
    rw [← Real.sqrt_sq_eq_abs]; simpa using Real.sqrt_le_sqrt hz
  have hxi0 : |ξ 0| ≤ 1 := hsq_abs1 (by linarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)])
  have hxi1 : |ξ 1| ≤ 1 := hsq_abs1 (by linarith [sq_nonneg (ξ 0), sq_nonneg (ξ 2)])
  have hxi2 : |ξ 2| ≤ 1 := hsq_abs1 (by linarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)])
  have hPdiff : |P_B - P_B₀| ≤ (15 * ε_B) * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    have hp_term : ∀ (x d y z : ℝ), |x| ≤ 1 → |d| ≤ ε_B →
        |2 * x * d * y * z| ≤ ε_B * (y ^ 2 + z ^ 2) := by
      intro x d y z hx hd
      have hxd : |x * d| ≤ ε_B := by
        rw [abs_mul]
        calc |x| * |d| ≤ 1 * ε_B :=
              mul_le_mul hx hd (abs_nonneg _) zero_le_one
          _ = ε_B := one_mul _
      have hyz : |2 * y * z| ≤ y ^ 2 + z ^ 2 := by
        have : |2 * y * z| = 2 * (|y| * |z|) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
        rw [this]
        have h0 : 0 ≤ y ^ 2 + z ^ 2 - 2 * (|y| * |z|) := by
          calc (0 : ℝ) ≤ (|y| - |z|) ^ 2 := sq_nonneg _
            _ = |y| ^ 2 + |z| ^ 2 - 2 * (|y| * |z|) := by ring
            _ = y ^ 2 + z ^ 2 - 2 * (|y| * |z|) := by rw [sq_abs, sq_abs]
        linarith
      have hrew : 2 * x * d * y * z = (x * d) * (2 * y * z) := by ring
      rw [hrew, abs_mul]
      exact mul_le_mul hxd hyz (abs_nonneg _) (le_of_lt hεB_pos)
    have hsub_P : P_B - P_B₀ =
        -(2 * ξ 0 * (B 0 1 - B₀ 0 1) * a0 * a0) - (2 * ξ 1 * (B 0 2 - B₀ 0 2) * a0 * a0) -
        (2 * ξ 2 * (B 0 3 - B₀ 0 3) * a0 * a0) -
        (2 * ξ 0 * (B 1 1 - B₀ 1 1) * a0 * a1) - (2 * ξ 0 * (B 1 2 - B₀ 1 2) * a0 * a2) -
        (2 * ξ 0 * (B 1 3 - B₀ 1 3) * a0 * a3) -
        (2 * ξ 1 * (B 2 1 - B₀ 2 1) * a0 * a1) - (2 * ξ 1 * (B 2 2 - B₀ 2 2) * a0 * a2) -
        (2 * ξ 1 * (B 2 3 - B₀ 2 3) * a0 * a3) -
        (2 * ξ 2 * (B 3 1 - B₀ 3 1) * a0 * a1) - (2 * ξ 2 * (B 3 2 - B₀ 3 2) * a0 * a2) -
        (2 * ξ 2 * (B 3 3 - B₀ 3 3) * a0 * a3) := by
      dsimp only [P_B, P_B₀]; ring
    rw [hsub_P]
    have hp01 := hp_term (ξ 0) (B 0 1 - B₀ 0 1) a0 a0 hxi0 (habs_entry 0 1)
    have hp02 := hp_term (ξ 1) (B 0 2 - B₀ 0 2) a0 a0 hxi1 (habs_entry 0 2)
    have hp03 := hp_term (ξ 2) (B 0 3 - B₀ 0 3) a0 a0 hxi2 (habs_entry 0 3)
    have hp11 := hp_term (ξ 0) (B 1 1 - B₀ 1 1) a0 a1 hxi0 (habs_entry 1 1)
    have hp12 := hp_term (ξ 0) (B 1 2 - B₀ 1 2) a0 a2 hxi0 (habs_entry 1 2)
    have hp13 := hp_term (ξ 0) (B 1 3 - B₀ 1 3) a0 a3 hxi0 (habs_entry 1 3)
    have hp21 := hp_term (ξ 1) (B 2 1 - B₀ 2 1) a0 a1 hxi1 (habs_entry 2 1)
    have hp22 := hp_term (ξ 1) (B 2 2 - B₀ 2 2) a0 a2 hxi1 (habs_entry 2 2)
    have hp23 := hp_term (ξ 1) (B 2 3 - B₀ 2 3) a0 a3 hxi1 (habs_entry 2 3)
    have hp31 := hp_term (ξ 2) (B 3 1 - B₀ 3 1) a0 a1 hxi2 (habs_entry 3 1)
    have hp32 := hp_term (ξ 2) (B 3 2 - B₀ 3 2) a0 a2 hxi2 (habs_entry 3 2)
    have hp33 := hp_term (ξ 2) (B 3 3 - B₀ 3 3) a0 a3 hxi2 (habs_entry 3 3)
    have htri12 : ∀ (t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 : ℝ),
        |-t1 - t2 - t3 - t4 - t5 - t6 - t7 - t8 - t9 - t10 - t11 - t12| ≤
          |t1| + |t2| + |t3| + |t4| + |t5| + |t6| + |t7| + |t8| + |t9| + |t10| + |t11| + |t12| := by
      intro t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
      have hneg : |-t1 - t2 - t3 - t4 - t5 - t6 - t7 - t8 - t9 - t10 - t11 - t12| =
          |t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 + t12| := by
        rw [← abs_neg]; congr 1; ring
      rw [hneg]
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      exact abs_add_le t1 t2
    have hεa1 : 0 ≤ ε_B * a1 ^ 2 := mul_nonneg (le_of_lt hεB_pos) (sq_nonneg a1)
    have hεa2 : 0 ≤ ε_B * a2 ^ 2 := mul_nonneg (le_of_lt hεB_pos) (sq_nonneg a2)
    have hεa3 : 0 ≤ ε_B * a3 ^ 2 := mul_nonneg (le_of_lt hεB_pos) (sq_nonneg a3)
    linarith [htri12
      (2 * ξ 0 * (B 0 1 - B₀ 0 1) * a0 * a0) (2 * ξ 1 * (B 0 2 - B₀ 0 2) * a0 * a0)
      (2 * ξ 2 * (B 0 3 - B₀ 0 3) * a0 * a0) (2 * ξ 0 * (B 1 1 - B₀ 1 1) * a0 * a1)
      (2 * ξ 0 * (B 1 2 - B₀ 1 2) * a0 * a2) (2 * ξ 0 * (B 1 3 - B₀ 1 3) * a0 * a3)
      (2 * ξ 1 * (B 2 1 - B₀ 2 1) * a0 * a1) (2 * ξ 1 * (B 2 2 - B₀ 2 2) * a0 * a2)
      (2 * ξ 1 * (B 2 3 - B₀ 2 3) * a0 * a3) (2 * ξ 2 * (B 3 1 - B₀ 3 1) * a0 * a1)
      (2 * ξ 2 * (B 3 2 - B₀ 3 2) * a0 * a2) (2 * ξ 2 * (B 3 3 - B₀ 3 3) * a0 * a3)]
  have hvEdiff : |v * E_B - v * E_B₀| ≤
      ((3 + 3 * η) * ε_B) * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    rw [← mul_sub, abs_mul, abs_of_pos hv_pos]
    calc v * |E_B - E_B₀|
        ≤ (1 + η) * (3 * ε_B * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2)) :=
          mul_le_mul hv_le hEdiff (abs_nonneg _) (by positivity)
      _ = ((3 + 3 * η) * ε_B) * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by ring
  have hεB_cone : (18 + 3 * η) * ε_B ≤ μ_cone := by
    have hpos_den : 0 < 2 * (16 + 4 * η) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hεB_cone_le (show 0 ≤ 18 + 3 * η by linarith)
    have h2 : (18 + 3 * η) * (μ_cone / (2 * (16 + 4 * η))) ≤ μ_cone := by
      rw [mul_div_assoc', div_le_iff₀ hpos_den]
      have hμ0 : 0 ≤ μ_cone := le_of_lt hμ_pos
      have h18 := mul_le_mul_of_nonneg_right (show 18 + 3 * η ≤ 2 * (16 + 4 * η) by linarith) hμ0
      linarith
    exact h1.trans h2
  have h1 := (abs_le.mp hvEdiff).1
  have h2 := (abs_le.mp hPdiff).1
  have hnonneg_sq : 0 ≤ a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 := by positivity
  have hpert := mul_le_mul_of_nonneg_right hεB_cone hnonneg_sq
  linarith

private lemma waveEnergy_coercive_and_cone_flux_nonneg
    {c r₀ T_star η : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (_hT : 0 ≤ T_star) (hη : 0 < η) :
    let m₀ : ℝ := min 1 ((c ^ 2)⁻¹ * Real.exp (-2 * T_star / r₀))
    let μ_cone : ℝ := min η (η ^ 2 / (1 + η)) * m₀
    let ε_B : ℝ := min (m₀ / 6) (μ_cone / (2 * (16 + 4 * η)))
    0 < m₀ ∧ 0 < ε_B ∧
    ∀ (q : SpacetimePt4) (B : Matrix (Fin 4) (Fin 4) ℝ)
      (u : SpacetimePt4 → ℝ) (ξ : Fin 3 → ℝ),
      0 ≤ q 0 → q 0 ≤ T_star →
      (∀ α β : Fin 4, |B α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β| ≤ ε_B) →
      (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 ≤ 1 →
      (m₀ / 2) * ((u q) ^ 2 + ∑ α : Fin 4, (pderivE4 α u q) ^ 2) ≤
        waveEnergyDensity4 (fun _ => B) u q ∧
      0 ≤ (Real.exp (-(q 0 / r₀)) + η) * waveEnergyDensity4 (fun _ => B) u q +
        ∑ i : Fin 3, ξ i * waveSpatialFlux4 (fun _ => B) u i q := by
  intro m₀ μ_cone ε_B
  have hm₀_pos : 0 < m₀ := lt_min zero_lt_one (by positivity)
  have hμ_pos : 0 < μ_cone := mul_pos (lt_min hη (by positivity)) hm₀_pos
  have hεB_pos : 0 < ε_B := lt_min (by positivity) (by positivity)
  refine ⟨hm₀_pos, hεB_pos, fun q B u ξ hq0 hqT hB hξ => ?_⟩
  have hB₀_eq := inv_kasnerWaveMetric4 (r₀ := r₀) hc q
  have hm₀_le_d3 : m₀ ≤ (c ^ 2)⁻¹ * Real.exp (-2 * q 0 / r₀) := by
    refine (min_le_right 1 _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr₀)
  have hd3_le_d1 : (c ^ 2)⁻¹ * Real.exp (-2 * q 0 / r₀) ≤ (c ^ 2)⁻¹ * Real.exp (4 * q 0 / r₀) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr₀)
  have hd1_le_d0 : (c ^ 2)⁻¹ * Real.exp (4 * q 0 / r₀) ≤ (c ^ 2)⁻¹ * Real.exp (6 * q 0 / r₀) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hr₀)
  have hexp_prod :
      ((c ^ 2)⁻¹ * Real.exp (4 * q 0 / r₀)) * (1 + η) ^ 2 ≤
        ((c ^ 2)⁻¹ * Real.exp (6 * q 0 / r₀)) * (Real.exp (-(q 0 / r₀)) + η) ^ 2 := by
    have h1 : Real.exp (6 * q 0 / r₀) = Real.exp (4 * q 0 / r₀) * (Real.exp (q 0 / r₀)) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (q 0 / r₀) * Real.exp (-(q 0 / r₀)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_eq : ((c ^ 2)⁻¹ * Real.exp (6 * q 0 / r₀)) * (Real.exp (-(q 0 / r₀)) + η) ^ 2 =
        ((c ^ 2)⁻¹ * Real.exp (4 * q 0 / r₀)) * (1 + η * Real.exp (q 0 / r₀)) ^ 2 := by
      rw [h1]
      calc ((c ^ 2)⁻¹ * (Real.exp (4 * q 0 / r₀) * (Real.exp (q 0 / r₀)) ^ 2)) *
            (Real.exp (-(q 0 / r₀)) + η) ^ 2
          = ((c ^ 2)⁻¹ * Real.exp (4 * q 0 / r₀)) *
              (Real.exp (q 0 / r₀) * Real.exp (-(q 0 / r₀)) + η * Real.exp (q 0 / r₀)) ^ 2 := by ring
        _ = ((c ^ 2)⁻¹ * Real.exp (4 * q 0 / r₀)) * (1 + η * Real.exp (q 0 / r₀)) ^ 2 := by rw [h2]
    rw [he_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hexp1 : 1 ≤ Real.exp (q 0 / r₀) :=
      Real.one_le_exp (div_nonneg hq0 (le_of_lt hr₀))
    have hη_le : 1 + η ≤ 1 + η * Real.exp (q 0 / r₀) := by
      have := mul_le_mul_of_nonneg_left hexp1 (le_of_lt hη)
      linarith
    exact pow_le_pow_left₀ (by positivity) hη_le 2
  have hv_le : Real.exp (-(q 0 / r₀)) + η ≤ 1 + η := by
    have : Real.exp (-(q 0 / r₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hq0 (le_of_lt hr₀)))
    linarith
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  unfold waveEnergyDensity4 waveSpatialFlux4
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
  exact waveEnergy_coercive_and_cone_flux_algebraic
    hm₀_pos hμ_pos hεB_pos hη (by positivity)
    (by linarith [Real.exp_pos (-(q 0 / r₀))]) hv_le
    (min_le_left _ _) hm₀_le_d3 hd3_le_d1 hd1_le_d0
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hm₀_pos))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hm₀_pos))
    (min_le_left _ _) (min_le_right _ _) hexp_prod
    (by rw [hB₀_eq, Matrix.diagonal_apply_eq]; dsimp [kasnerWaveSign, kasnerWaveExpCoeff]; ring_nf)
    (by rw [hB₀_eq, Matrix.diagonal_apply_eq]; dsimp [kasnerWaveSign, kasnerWaveExpCoeff]; ring_nf)
    (by rw [hB₀_eq, Matrix.diagonal_apply_eq]; dsimp [kasnerWaveSign, kasnerWaveExpCoeff]; ring_nf)
    (by rw [hB₀_eq, Matrix.diagonal_apply_eq]; dsimp [kasnerWaveSign, kasnerWaveExpCoeff]; ring_nf)
    (fun α β hne => by rw [hB₀_eq, Matrix.diagonal_apply_ne _ hne])
    hB hξ

private lemma abs_mul_sub_mul_le (x₁ y₁ x₂ y₂ : ℝ) :
    |x₁ * y₁ - x₂ * y₂| ≤ |x₁ - x₂| * |y₁| + |x₂| * |y₁ - y₂| := by
  have h : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
  rw [h]
  simpa only [abs_mul] using abs_add_le ((x₁ - x₂) * y₁) (x₂ * (y₁ - y₂))

private lemma abs_mul3_sub_mul3_le (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    |x₁ * y₁ * z₁ - x₂ * y₂ * z₂| ≤
      |x₁ - x₂| * |y₁| * |z₁| + |x₂| * |y₁ - y₂| * |z₁| + |x₂| * |y₂| * |z₁ - z₂| := by
  have h : x₁ * y₁ * z₁ - x₂ * y₂ * z₂ =
      ((x₁ - x₂) * y₁) * z₁ + (x₂ * (y₁ - y₂)) * z₁ + (x₂ * y₂) * (z₁ - z₂) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have h12 := abs_add_le (((x₁ - x₂) * y₁) * z₁) ((x₂ * (y₁ - y₂)) * z₁)
  simp only [abs_mul] at h12 ⊢
  linarith

private lemma abs_sum_fin4_le {f : Fin 4 → ℝ} {K : ℝ} (hf : ∀ α : Fin 4, |f α| ≤ K) :
    |∑ α : Fin 4, f α| ≤ 4 * K := by
  calc |∑ α : Fin 4, f α| ≤ ∑ α : Fin 4, |f α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _α : Fin 4, K := Finset.sum_le_sum fun α _ => hf α
    _ = 4 * K := by simp

private lemma abs_sum_fin4_sq_le {f : Fin 4 → Fin 4 → ℝ} {K : ℝ}
    (hf : ∀ α β : Fin 4, |f α β| ≤ K) :
    |∑ α : Fin 4, ∑ β : Fin 4, f α β| ≤ 16 * K := by
  have h1 : ∀ α : Fin 4, |∑ β : Fin 4, f α β| ≤ 4 * K :=
    fun α => abs_sum_fin4_le (hf α)
  calc |∑ α : Fin 4, ∑ β : Fin 4, f α β| ≤ 4 * (4 * K) := abs_sum_fin4_le h1
    _ = 16 * K := by ring

private lemma abs_harmonicLowerOrder4_sub_le
    {M : ℝ} (hM : 1 ≤ M)
    {A A₀ B B₀ : Matrix (Fin 4) (Fin 4) ℝ}
    {D D₀ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hBA : B * A = 1) (hA₀B₀ : A₀ * B₀ = 1)
    (hA : ∀ α β : Fin 4, |A α β| ≤ M)
    (_hA₀ : ∀ α β : Fin 4, |A₀ α β| ≤ M)
    (hB : ∀ α β : Fin 4, |B α β| ≤ M)
    (hB₀ : ∀ α β : Fin 4, |B₀ α β| ≤ M)
    (hD : ∀ κ α β : Fin 4, |D κ α β| ≤ M)
    (hD₀ : ∀ κ α β : Fin 4, |D₀ κ α β| ≤ M) :
    let Δ : ℝ := (∑ γ : Fin 4, ∑ δ : Fin 4, |A γ δ - A₀ γ δ|) +
      (∑ κ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, |D κ γ δ - D₀ κ γ δ|)
    (∀ σ τ : Fin 4, |B σ τ - B₀ σ τ| ≤ M ^ 2 * Δ) ∧
    (∀ μ ν : Fin 4,
      |harmonicLowerOrder4 A B D μ ν - harmonicLowerOrder4 A₀ B₀ D₀ μ ν| ≤
        (200000 * M ^ 7) * Δ) := by
  intro Δ
  have hM0 : 0 ≤ M := by linarith
  have hΔ0 : 0 ≤ Δ := by
    dsimp [Δ]
    exact add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hA_diff_le : (∑ γ : Fin 4, ∑ δ : Fin 4, |A γ δ - A₀ γ δ|) ≤ Δ := by
    dsimp [Δ]
    linarith [show 0 ≤ ∑ κ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, |D κ γ δ - D₀ κ γ δ| from
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _]
  have hD_entry_le : ∀ κ γ δ : Fin 4, |D κ γ δ - D₀ κ γ δ| ≤ Δ := by
    intro κ γ δ
    have h1 : |D κ γ δ - D₀ κ γ δ| ≤ ∑ δ' : Fin 4, |D κ γ δ' - D₀ κ γ δ'| :=
      Finset.single_le_sum (f := fun δ' : Fin 4 => |D κ γ δ' - D₀ κ γ δ'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ δ)
    have h2 : (∑ δ' : Fin 4, |D κ γ δ' - D₀ κ γ δ'|) ≤
        ∑ γ' : Fin 4, ∑ δ' : Fin 4, |D κ γ' δ' - D₀ κ γ' δ'| :=
      Finset.single_le_sum
        (f := fun γ' : Fin 4 => ∑ δ' : Fin 4, |D κ γ' δ' - D₀ κ γ' δ'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
    have h3 : (∑ γ' : Fin 4, ∑ δ' : Fin 4, |D κ γ' δ' - D₀ κ γ' δ'|) ≤
        ∑ κ' : Fin 4, ∑ γ' : Fin 4, ∑ δ' : Fin 4, |D κ' γ' δ' - D₀ κ' γ' δ'| :=
      Finset.single_le_sum
        (f := fun κ' : Fin 4 => ∑ γ' : Fin 4, ∑ δ' : Fin 4, |D κ' γ' δ' - D₀ κ' γ' δ'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ κ)
    have h4 : (∑ γ' : Fin 4, ∑ δ' : Fin 4, |A γ' δ' - A₀ γ' δ'|) ≥ 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [Δ]; linarith
  have hA_entry_le : ∀ γ δ : Fin 4, |A γ δ - A₀ γ δ| ≤ Δ := by
    intro γ δ
    have h1 : |A γ δ - A₀ γ δ| ≤ ∑ δ' : Fin 4, |A γ δ' - A₀ γ δ'| :=
      Finset.single_le_sum (f := fun δ' : Fin 4 => |A γ δ' - A₀ γ δ'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ δ)
    have h2 : (∑ δ' : Fin 4, |A γ δ' - A₀ γ δ'|) ≤
        ∑ γ' : Fin 4, ∑ δ' : Fin 4, |A γ' δ' - A₀ γ' δ'| :=
      Finset.single_le_sum
        (f := fun γ' : Fin 4 => ∑ δ' : Fin 4, |A γ' δ' - A₀ γ' δ'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
    linarith
  have hB_sub : ∀ σ τ : Fin 4, |B σ τ - B₀ σ τ| ≤ M ^ 2 * Δ := by
    have hmat : B - B₀ = -(B * (A - A₀) * B₀) := by
      have : B * (A - A₀) * B₀ = B₀ - B := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hBA, Matrix.one_mul,
            Matrix.mul_assoc, hA₀B₀, Matrix.mul_one]
      rw [this]; abel
    intro σ τ
    have hentry : B σ τ - B₀ σ τ =
        -∑ γ : Fin 4, ∑ δ : Fin 4, B σ γ * (A γ δ - A₀ γ δ) * B₀ δ τ := by
      have h0 := congr_fun (congr_fun hmat σ) τ
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul] at h0
      rw [h0, Finset.sum_comm]
    rw [hentry, abs_neg]
    calc |∑ γ : Fin 4, ∑ δ : Fin 4, B σ γ * (A γ δ - A₀ γ δ) * B₀ δ τ|
        ≤ ∑ γ : Fin 4, ∑ δ : Fin 4, |B σ γ * (A γ δ - A₀ γ δ) * B₀ δ τ| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun γ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ γ : Fin 4, ∑ δ : Fin 4, M ^ 2 * |A γ δ - A₀ γ δ| := by
          refine Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun δ _ => ?_
          rw [abs_mul, abs_mul]
          calc |B σ γ| * |A γ δ - A₀ γ δ| * |B₀ δ τ|
              ≤ (M * |A γ δ - A₀ γ δ|) * M :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hB σ γ) (abs_nonneg _))
                  (hB₀ δ τ) (abs_nonneg _) (by positivity)
            _ = M ^ 2 * |A γ δ - A₀ γ δ| := by ring
      _ = M ^ 2 * (∑ γ : Fin 4, ∑ δ : Fin 4, |A γ δ - A₀ γ δ|) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ M ^ 2 * Δ := mul_le_mul_of_nonneg_left hA_diff_le (sq_nonneg M)
  refine ⟨hB_sub, fun μ ν => ?_⟩
  let dB := fun α σ τ : Fin 4 => -∑ γ : Fin 4, ∑ δ : Fin 4, B σ γ * D α γ δ * B δ τ
  let dB₀ := fun α σ τ : Fin 4 => -∑ γ : Fin 4, ∑ δ : Fin 4, B₀ σ γ * D₀ α γ δ * B₀ δ τ
  let Γ := fun ρ α β : Fin 4 =>
    (1 / 2 : ℝ) * ∑ σ : Fin 4, B ρ σ * (D α β σ + D β α σ - D σ α β)
  let Γ₀ := fun ρ α β : Fin 4 =>
    (1 / 2 : ℝ) * ∑ σ : Fin 4, B₀ ρ σ * (D₀ α β σ + D₀ β α σ - D₀ σ α β)
  let dΓ1 := fun α ρ β σ : Fin 4 =>
    (1 / 2 : ℝ) * ∑ τ : Fin 4, dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ)
  let dΓ1₀ := fun α ρ β σ : Fin 4 =>
    (1 / 2 : ℝ) * ∑ τ : Fin 4, dB₀ α ρ τ * (D₀ β σ τ + D₀ σ β τ - D₀ τ β σ)
  let dH1 := fun κ ρ : Fin 4 =>
    ∑ α : Fin 4, ∑ β : Fin 4, (dB κ α β * Γ ρ α β + B α β * dΓ1 κ ρ α β)
  let dH1₀ := fun κ ρ : Fin 4 =>
    ∑ α : Fin 4, ∑ β : Fin 4, (dB₀ κ α β * Γ₀ ρ α β + B₀ α β * dΓ1₀ κ ρ α β)
  have hMpow : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b :=
    fun hab => pow_le_pow_right₀ hM hab
  have hdB_bd : ∀ α σ τ : Fin 4, |dB α σ τ| ≤ 16 * M ^ 3 ∧ |dB₀ α σ τ| ≤ 16 * M ^ 3 := by
    intro α σ τ
    constructor
    · dsimp [dB]; rw [abs_neg]
      refine abs_sum_fin4_sq_le fun γ δ => ?_
      rw [abs_mul, abs_mul]
      calc |B σ γ| * |D α γ δ| * |B δ τ|
          ≤ (M * M) * M := mul_le_mul (mul_le_mul (hB _ _) (hD _ _ _) (abs_nonneg _) hM0)
              (hB _ _) (abs_nonneg _) (by positivity)
        _ = M ^ 3 := by ring
    · dsimp [dB₀]; rw [abs_neg]
      refine abs_sum_fin4_sq_le fun γ δ => ?_
      rw [abs_mul, abs_mul]
      calc |B₀ σ γ| * |D₀ α γ δ| * |B₀ δ τ|
          ≤ (M * M) * M := mul_le_mul (mul_le_mul (hB₀ _ _) (hD₀ _ _ _) (abs_nonneg _) hM0)
              (hB₀ _ _) (abs_nonneg _) (by positivity)
        _ = M ^ 3 := by ring
  have hdB_diff : ∀ α σ τ : Fin 4, |dB α σ τ - dB₀ α σ τ| ≤ 48 * M ^ 4 * Δ := by
    intro α σ τ
    have hEq : dB α σ τ - dB₀ α σ τ =
        -∑ γ : Fin 4, ∑ δ : Fin 4,
          (B σ γ * D α γ δ * B δ τ - B₀ σ γ * D₀ α γ δ * B₀ δ τ) := by
      calc dB α σ τ - dB₀ α σ τ
          = -((∑ γ : Fin 4, ∑ δ : Fin 4, B σ γ * D α γ δ * B δ τ) -
              (∑ γ : Fin 4, ∑ δ : Fin 4, B₀ σ γ * D₀ α γ δ * B₀ δ τ)) := by
              dsimp [dB, dB₀]; ring
        _ = -∑ γ : Fin 4, ∑ δ : Fin 4,
              (B σ γ * D α γ δ * B δ τ - B₀ σ γ * D₀ α γ δ * B₀ δ τ) := by
              congr 1
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun γ _ => (Finset.sum_sub_distrib _ _).symm
    rw [hEq, abs_neg]
    calc |∑ γ : Fin 4, ∑ δ : Fin 4,
            (B σ γ * D α γ δ * B δ τ - B₀ σ γ * D₀ α γ δ * B₀ δ τ)|
        ≤ 16 * (3 * M ^ 4 * Δ) := by
          refine abs_sum_fin4_sq_le fun γ δ => ?_
          have h3 := abs_mul3_sub_mul3_le (B σ γ) (D α γ δ) (B δ τ)
            (B₀ σ γ) (D₀ α γ δ) (B₀ δ τ)
          have t1 : |B σ γ - B₀ σ γ| * |D α γ δ| * |B δ τ| ≤ (M ^ 2 * Δ) * M * M :=
            mul_le_mul (mul_le_mul (hB_sub _ _) (hD _ _ _) (abs_nonneg _) (by positivity))
              (hB _ _) (abs_nonneg _) (by positivity)
          have t2 : |B₀ σ γ| * |D α γ δ - D₀ α γ δ| * |B δ τ| ≤ M * Δ * M :=
            mul_le_mul (mul_le_mul (hB₀ _ _) (hD_entry_le _ _ _) (abs_nonneg _) hM0)
              (hB _ _) (abs_nonneg _) (by positivity)
          have t3 : |B₀ σ γ| * |D₀ α γ δ| * |B δ τ - B₀ δ τ| ≤ M * M * (M ^ 2 * Δ) :=
            mul_le_mul (mul_le_mul (hB₀ _ _) (hD₀ _ _ _) (abs_nonneg _) hM0)
              (hB_sub _ _) (abs_nonneg _) (by positivity)
          have hm24 : M ^ 2 * Δ ≤ M ^ 4 * Δ :=
            mul_le_mul_of_nonneg_right (hMpow (by norm_num : 2 ≤ 4)) hΔ0
          linarith
      _ = 48 * M ^ 4 * Δ := by ring
  have hD3_bd : ∀ α β σ : Fin 4,
      |D α β σ + D β α σ - D σ α β| ≤ 3 * M ∧
      |D₀ α β σ + D₀ β α σ - D₀ σ α β| ≤ 3 * M ∧
      |(D α β σ + D β α σ - D σ α β) - (D₀ α β σ + D₀ β α σ - D₀ σ α β)| ≤ 3 * Δ := by
    intro α β σ
    refine ⟨?_, ?_, ?_⟩
    · linarith [abs_sub (D α β σ + D β α σ) (D σ α β),
        abs_add_le (D α β σ) (D β α σ), hD α β σ, hD β α σ, hD σ α β]
    · linarith [abs_sub (D₀ α β σ + D₀ β α σ) (D₀ σ α β),
        abs_add_le (D₀ α β σ) (D₀ β α σ), hD₀ α β σ, hD₀ β α σ, hD₀ σ α β]
    · have hrew : (D α β σ + D β α σ - D σ α β) - (D₀ α β σ + D₀ β α σ - D₀ σ α β) =
          (D α β σ - D₀ α β σ) + (D β α σ - D₀ β α σ) - (D σ α β - D₀ σ α β) := by ring
      rw [hrew]
      linarith [abs_sub ((D α β σ - D₀ α β σ) + (D β α σ - D₀ β α σ)) (D σ α β - D₀ σ α β),
        abs_add_le (D α β σ - D₀ α β σ) (D β α σ - D₀ β α σ),
        hD_entry_le α β σ, hD_entry_le β α σ, hD_entry_le σ α β]
  have hΓ_bd : ∀ ρ α β : Fin 4,
      |Γ ρ α β| ≤ 6 * M ^ 2 ∧ |Γ₀ ρ α β| ≤ 6 * M ^ 2 ∧
      |Γ ρ α β - Γ₀ ρ α β| ≤ 12 * M ^ 3 * Δ := by
    intro ρ α β
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Γ]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ σ : Fin 4, B ρ σ * (D α β σ + D β α σ - D σ α β)| ≤ 4 * (3 * M ^ 2) := by
        refine abs_sum_fin4_le fun σ => ?_
        rw [abs_mul]
        calc |B ρ σ| * |D α β σ + D β α σ - D σ α β| ≤ M * (3 * M) :=
              mul_le_mul (hB _ _) (hD3_bd α β σ).1 (abs_nonneg _) hM0
          _ = 3 * M ^ 2 := by ring
      linarith
    · dsimp [Γ₀]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ σ : Fin 4, B₀ ρ σ * (D₀ α β σ + D₀ β α σ - D₀ σ α β)| ≤ 4 * (3 * M ^ 2) := by
        refine abs_sum_fin4_le fun σ => ?_
        rw [abs_mul]
        calc |B₀ ρ σ| * |D₀ α β σ + D₀ β α σ - D₀ σ α β| ≤ M * (3 * M) :=
              mul_le_mul (hB₀ _ _) (hD3_bd α β σ).2.1 (abs_nonneg _) hM0
          _ = 3 * M ^ 2 := by ring
      linarith
    · have hEq : Γ ρ α β - Γ₀ ρ α β = (1 / 2 : ℝ) * ∑ σ : Fin 4,
          (B ρ σ * (D α β σ + D β α σ - D σ α β) -
           B₀ ρ σ * (D₀ α β σ + D₀ β α σ - D₀ σ α β)) := by
        dsimp [Γ, Γ₀]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ σ : Fin 4,
          (B ρ σ * (D α β σ + D β α σ - D σ α β) -
           B₀ ρ σ * (D₀ α β σ + D₀ β α σ - D₀ σ α β))| ≤ 4 * (6 * M ^ 3 * Δ) := by
        refine abs_sum_fin4_le fun σ => ?_
        have h2 := abs_mul_sub_mul_le (B ρ σ) (D α β σ + D β α σ - D σ α β)
          (B₀ ρ σ) (D₀ α β σ + D₀ β α σ - D₀ σ α β)
        have t1 : |B ρ σ - B₀ ρ σ| * |D α β σ + D β α σ - D σ α β| ≤ (M ^ 2 * Δ) * (3 * M) :=
          mul_le_mul (hB_sub _ _) (hD3_bd α β σ).1 (abs_nonneg _) (by positivity)
        have t2 : |B₀ ρ σ| *
            |(D α β σ + D β α σ - D σ α β) - (D₀ α β σ + D₀ β α σ - D₀ σ α β)| ≤ M * (3 * Δ) :=
          mul_le_mul (hB₀ _ _) (hD3_bd α β σ).2.2 (abs_nonneg _) hM0
        have hm13 : M * Δ ≤ M ^ 3 * Δ :=
          mul_le_mul_of_nonneg_right (by simpa using hMpow (by norm_num : 1 ≤ 3)) hΔ0
        linarith
      linarith
  have hdΓ1_bd : ∀ α ρ β σ : Fin 4,
      |dΓ1 α ρ β σ| ≤ 96 * M ^ 4 ∧ |dΓ1₀ α ρ β σ| ≤ 96 * M ^ 4 ∧
      |dΓ1 α ρ β σ - dΓ1₀ α ρ β σ| ≤ 384 * M ^ 5 * Δ := by
    intro α ρ β σ
    refine ⟨?_, ?_, ?_⟩
    · dsimp [dΓ1]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ τ : Fin 4, dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ)| ≤ 4 * (48 * M ^ 4) := by
        refine abs_sum_fin4_le fun τ => ?_
        rw [abs_mul]
        calc |dB α ρ τ| * |D β σ τ + D σ β τ - D τ β σ| ≤ (16 * M ^ 3) * (3 * M) :=
              mul_le_mul (hdB_bd _ _ _).1 (hD3_bd β σ τ).1 (abs_nonneg _) (by positivity)
          _ = 48 * M ^ 4 := by ring
      linarith
    · dsimp [dΓ1₀]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ τ : Fin 4, dB₀ α ρ τ * (D₀ β σ τ + D₀ σ β τ - D₀ τ β σ)| ≤ 4 * (48 * M ^ 4) := by
        refine abs_sum_fin4_le fun τ => ?_
        rw [abs_mul]
        calc |dB₀ α ρ τ| * |D₀ β σ τ + D₀ σ β τ - D₀ τ β σ| ≤ (16 * M ^ 3) * (3 * M) :=
              mul_le_mul (hdB_bd _ _ _).2 (hD3_bd β σ τ).2.1 (abs_nonneg _) (by positivity)
          _ = 48 * M ^ 4 := by ring
      linarith
    · have hEq : dΓ1 α ρ β σ - dΓ1₀ α ρ β σ = (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ) -
           dB₀ α ρ τ * (D₀ β σ τ + D₀ σ β τ - D₀ τ β σ)) := by
        dsimp [dΓ1, dΓ1₀]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs : |∑ τ : Fin 4,
          (dB α ρ τ * (D β σ τ + D σ β τ - D τ β σ) -
           dB₀ α ρ τ * (D₀ β σ τ + D₀ σ β τ - D₀ τ β σ))| ≤ 4 * (192 * M ^ 5 * Δ) := by
        refine abs_sum_fin4_le fun τ => ?_
        have h2 := abs_mul_sub_mul_le (dB α ρ τ) (D β σ τ + D σ β τ - D τ β σ)
          (dB₀ α ρ τ) (D₀ β σ τ + D₀ σ β τ - D₀ τ β σ)
        have t1 : |dB α ρ τ - dB₀ α ρ τ| * |D β σ τ + D σ β τ - D τ β σ| ≤
            (48 * M ^ 4 * Δ) * (3 * M) :=
          mul_le_mul (hdB_diff _ _ _) (hD3_bd β σ τ).1 (abs_nonneg _) (by positivity)
        have t2 : |dB₀ α ρ τ| *
            |(D β σ τ + D σ β τ - D τ β σ) - (D₀ β σ τ + D₀ σ β τ - D₀ τ β σ)| ≤
            (16 * M ^ 3) * (3 * Δ) :=
          mul_le_mul (hdB_bd _ _ _).2 (hD3_bd β σ τ).2.2 (abs_nonneg _) (by positivity)
        have hm35 : M ^ 3 * Δ ≤ M ^ 5 * Δ :=
          mul_le_mul_of_nonneg_right (hMpow (by norm_num : 3 ≤ 5)) hΔ0
        linarith
      linarith
  have hdH1_bd : ∀ κ ρ : Fin 4,
      |dH1₀ κ ρ| ≤ 3072 * M ^ 5 ∧ |dH1 κ ρ - dH1₀ κ ρ| ≤ 15360 * M ^ 6 * Δ := by
    intro κ ρ
    constructor
    · dsimp [dH1₀]
      have hs : |∑ α : Fin 4, ∑ β : Fin 4, (dB₀ κ α β * Γ₀ ρ α β + B₀ α β * dΓ1₀ κ ρ α β)| ≤
          16 * (192 * M ^ 5) := by
        refine abs_sum_fin4_sq_le fun α β => ?_
        have t1 : |dB₀ κ α β * Γ₀ ρ α β| ≤ (16 * M ^ 3) * (6 * M ^ 2) := by
          rw [abs_mul]; exact mul_le_mul (hdB_bd _ _ _).2 (hΓ_bd _ _ _).2.1 (abs_nonneg _) (by positivity)
        have t2 : |B₀ α β * dΓ1₀ κ ρ α β| ≤ M * (96 * M ^ 4) := by
          rw [abs_mul]; exact mul_le_mul (hB₀ _ _) (hdΓ1_bd _ _ _ _).2.1 (abs_nonneg _) hM0
        linarith [abs_add_le (dB₀ κ α β * Γ₀ ρ α β) (B₀ α β * dΓ1₀ κ ρ α β)]
      linarith
    · have hEq : dH1 κ ρ - dH1₀ κ ρ = ∑ α : Fin 4, ∑ β : Fin 4,
          ((dB κ α β * Γ ρ α β - dB₀ κ α β * Γ₀ ρ α β) +
           (B α β * dΓ1 κ ρ α β - B₀ α β * dΓ1₀ κ ρ α β)) := by
        dsimp [dH1, dH1₀]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => by ring
      rw [hEq]
      have hs : |∑ α : Fin 4, ∑ β : Fin 4,
          ((dB κ α β * Γ ρ α β - dB₀ κ α β * Γ₀ ρ α β) +
           (B α β * dΓ1 κ ρ α β - B₀ α β * dΓ1₀ κ ρ α β))| ≤ 16 * (960 * M ^ 6 * Δ) := by
        refine abs_sum_fin4_sq_le fun α β => ?_
        have hp1 := abs_mul_sub_mul_le (dB κ α β) (Γ ρ α β) (dB₀ κ α β) (Γ₀ ρ α β)
        have hp2 := abs_mul_sub_mul_le (B α β) (dΓ1 κ ρ α β) (B₀ α β) (dΓ1₀ κ ρ α β)
        have u1 : |dB κ α β - dB₀ κ α β| * |Γ ρ α β| ≤ (48 * M ^ 4 * Δ) * (6 * M ^ 2) :=
          mul_le_mul (hdB_diff _ _ _) (hΓ_bd _ _ _).1 (abs_nonneg _) (by positivity)
        have u2 : |dB₀ κ α β| * |Γ ρ α β - Γ₀ ρ α β| ≤ (16 * M ^ 3) * (12 * M ^ 3 * Δ) :=
          mul_le_mul (hdB_bd _ _ _).2 (hΓ_bd _ _ _).2.2 (abs_nonneg _) (by positivity)
        have u3 : |B α β - B₀ α β| * |dΓ1 κ ρ α β| ≤ (M ^ 2 * Δ) * (96 * M ^ 4) :=
          mul_le_mul (hB_sub _ _) (hdΓ1_bd _ _ _ _).1 (abs_nonneg _) (by positivity)
        have u4 : |B₀ α β| * |dΓ1 κ ρ α β - dΓ1₀ κ ρ α β| ≤ M * (384 * M ^ 5 * Δ) :=
          mul_le_mul (hB₀ _ _) (hdΓ1_bd _ _ _ _).2.2 (abs_nonneg _) hM0
        linarith [abs_add_le (dB κ α β * Γ ρ α β - dB₀ κ α β * Γ₀ ρ α β)
          (B α β * dΓ1 κ ρ α β - B₀ α β * dΓ1₀ κ ρ α β)]
      linarith
  -- Assemble the full difference `harmonicLowerOrder4 A B D μ ν - harmonicLowerOrder4 A₀ B₀ D₀ μ ν`:
  have hQ_sub :
      harmonicLowerOrder4 A B D μ ν - harmonicLowerOrder4 A₀ B₀ D₀ μ ν =
      2 * (∑ α : Fin 4,
            ((dΓ1 α α ν μ - dΓ1₀ α α ν μ) - (dΓ1 ν α α μ - dΓ1₀ ν α α μ) +
              ∑ κ : Fin 4,
                ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
                 (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ)))) -
        (∑ ρ : Fin 4, (A μ ρ * dH1 ν ρ - A₀ μ ρ * dH1₀ ν ρ)) -
        (∑ ρ : Fin 4, (A ν ρ * dH1 μ ρ - A₀ ν ρ * dH1₀ μ ρ)) := by
    have hQA : harmonicLowerOrder4 A B D μ ν =
        2 * (∑ α : Fin 4, (dΓ1 α α ν μ - dΓ1 ν α α μ +
          ∑ κ : Fin 4, (Γ α α κ * Γ κ ν μ - Γ α ν κ * Γ κ α μ))) -
        (∑ ρ : Fin 4, A μ ρ * dH1 ν ρ) - (∑ ρ : Fin 4, A ν ρ * dH1 μ ρ) := rfl
    have hQA₀ : harmonicLowerOrder4 A₀ B₀ D₀ μ ν =
        2 * (∑ α : Fin 4, (dΓ1₀ α α ν μ - dΓ1₀ ν α α μ +
          ∑ κ : Fin 4, (Γ₀ α α κ * Γ₀ κ ν μ - Γ₀ α ν κ * Γ₀ κ α μ))) -
        (∑ ρ : Fin 4, A₀ μ ρ * dH1₀ ν ρ) - (∑ ρ : Fin 4, A₀ ν ρ * dH1₀ μ ρ) := rfl
    rw [hQA, hQA₀]
    have h1 : (∑ α : Fin 4,
          ((dΓ1 α α ν μ - dΓ1₀ α α ν μ) - (dΓ1 ν α α μ - dΓ1₀ ν α α μ) +
            ∑ κ : Fin 4,
              ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
               (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ)))) =
        (∑ α : Fin 4, (dΓ1 α α ν μ - dΓ1 ν α α μ +
          ∑ κ : Fin 4, (Γ α α κ * Γ κ ν μ - Γ α ν κ * Γ κ α μ))) -
        (∑ α : Fin 4, (dΓ1₀ α α ν μ - dΓ1₀ ν α α μ +
          ∑ κ : Fin 4, (Γ₀ α α κ * Γ₀ κ ν μ - Γ₀ α ν κ * Γ₀ κ α μ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hk : (∑ κ : Fin 4,
            ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
             (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ))) =
          (∑ κ : Fin 4, (Γ α α κ * Γ κ ν μ - Γ α ν κ * Γ κ α μ)) -
          (∑ κ : Fin 4, (Γ₀ α α κ * Γ₀ κ ν μ - Γ₀ α ν κ * Γ₀ κ α μ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun κ _ => by ring
      rw [hk]; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hQ_sub]
  have hpart1 : |∑ α : Fin 4,
      ((dΓ1 α α ν μ - dΓ1₀ α α ν μ) - (dΓ1 ν α α μ - dΓ1₀ ν α α μ) +
        ∑ κ : Fin 4,
          ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
           (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ)))| ≤ 4 * (1920 * M ^ 5 * Δ) := by
    refine abs_sum_fin4_le fun α => ?_
    have hinner : |∑ κ : Fin 4,
        ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
         (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ))| ≤ 4 * (288 * M ^ 5 * Δ) := by
      refine abs_sum_fin4_le fun κ => ?_
      have g1 := abs_mul_sub_mul_le (Γ α α κ) (Γ κ ν μ) (Γ₀ α α κ) (Γ₀ κ ν μ)
      have g2 := abs_mul_sub_mul_le (Γ α ν κ) (Γ κ α μ) (Γ₀ α ν κ) (Γ₀ κ α μ)
      have v1 : |Γ α α κ - Γ₀ α α κ| * |Γ κ ν μ| ≤ (12 * M ^ 3 * Δ) * (6 * M ^ 2) :=
        mul_le_mul (hΓ_bd _ _ _).2.2 (hΓ_bd _ _ _).1 (abs_nonneg _) (by positivity)
      have v2 : |Γ₀ α α κ| * |Γ κ ν μ - Γ₀ κ ν μ| ≤ (6 * M ^ 2) * (12 * M ^ 3 * Δ) :=
        mul_le_mul (hΓ_bd _ _ _).2.1 (hΓ_bd _ _ _).2.2 (abs_nonneg _) (by positivity)
      have v3 : |Γ α ν κ - Γ₀ α ν κ| * |Γ κ α μ| ≤ (12 * M ^ 3 * Δ) * (6 * M ^ 2) :=
        mul_le_mul (hΓ_bd _ _ _).2.2 (hΓ_bd _ _ _).1 (abs_nonneg _) (by positivity)
      have v4 : |Γ₀ α ν κ| * |Γ κ α μ - Γ₀ κ α μ| ≤ (6 * M ^ 2) * (12 * M ^ 3 * Δ) :=
        mul_le_mul (hΓ_bd _ _ _).2.1 (hΓ_bd _ _ _).2.2 (abs_nonneg _) (by positivity)
      linarith [abs_sub (Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ)
        (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ)]
    have d1 := (hdΓ1_bd α α ν μ).2.2
    have d2 := (hdΓ1_bd ν α α μ).2.2
    linarith [abs_add_le ((dΓ1 α α ν μ - dΓ1₀ α α ν μ) - (dΓ1 ν α α μ - dΓ1₀ ν α α μ))
      (∑ κ : Fin 4, ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
        (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ))),
      abs_sub (dΓ1 α α ν μ - dΓ1₀ α α ν μ) (dΓ1 ν α α μ - dΓ1₀ ν α α μ)]
  have hpart_H : ∀ κ η : Fin 4,
      |∑ ρ : Fin 4, (A κ ρ * dH1 η ρ - A₀ κ ρ * dH1₀ η ρ)| ≤ 4 * (18432 * M ^ 7 * Δ) := by
    intro κ η
    refine abs_sum_fin4_le fun ρ => ?_
    have hm' : |A κ ρ * dH1 η ρ - A₀ κ ρ * dH1₀ η ρ| ≤
        |A κ ρ| * |dH1 η ρ - dH1₀ η ρ| + |A κ ρ - A₀ κ ρ| * |dH1₀ η ρ| := by
      have : A κ ρ * dH1 η ρ - A₀ κ ρ * dH1₀ η ρ =
          A κ ρ * (dH1 η ρ - dH1₀ η ρ) + (A κ ρ - A₀ κ ρ) * dH1₀ η ρ := by ring
      rw [this]
      simpa only [abs_mul] using
        abs_add_le (A κ ρ * (dH1 η ρ - dH1₀ η ρ)) ((A κ ρ - A₀ κ ρ) * dH1₀ η ρ)
    have w1 : |A κ ρ| * |dH1 η ρ - dH1₀ η ρ| ≤ M * (15360 * M ^ 6 * Δ) :=
      mul_le_mul (hA _ _) (hdH1_bd η ρ).2 (abs_nonneg _) hM0
    have w2 : |A κ ρ - A₀ κ ρ| * |dH1₀ η ρ| ≤ Δ * (3072 * M ^ 5) :=
      mul_le_mul (hA_entry_le _ _) (hdH1_bd η ρ).1 (abs_nonneg _) hΔ0
    have hm57 : 3072 * (M ^ 5 * Δ) ≤ 3072 * (M ^ 7 * Δ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hMpow (by norm_num : 5 ≤ 7)) hΔ0) (by norm_num)
    linarith
  have hm57_1 : 4 * (1920 * M ^ 5 * Δ) ≤ 7680 * (M ^ 7 * Δ) := by
    calc 4 * (1920 * M ^ 5 * Δ) = 7680 * (M ^ 5 * Δ) := by ring
      _ ≤ 7680 * (M ^ 7 * Δ) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hMpow (by norm_num : 5 ≤ 7)) hΔ0) (by norm_num)
  have hpart1' : |∑ α : Fin 4,
      ((dΓ1 α α ν μ - dΓ1₀ α α ν μ) - (dΓ1 ν α α μ - dΓ1₀ ν α α μ) +
        ∑ κ : Fin 4,
          ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
           (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ)))| ≤ 7680 * (M ^ 7 * Δ) :=
    hpart1.trans hm57_1
  have hp2 : |∑ ρ : Fin 4, (A μ ρ * dH1 ν ρ - A₀ μ ρ * dH1₀ ν ρ)| ≤ 73728 * (M ^ 7 * Δ) :=
    (hpart_H μ ν).trans (le_of_eq (by ring))
  have hp3 : |∑ ρ : Fin 4, (A ν ρ * dH1 μ ρ - A₀ ν ρ * dH1₀ μ ρ)| ≤ 73728 * (M ^ 7 * Δ) :=
    (hpart_H ν μ).trans (le_of_eq (by ring))
  have hm7_nonneg : 0 ≤ M ^ 7 * Δ := mul_nonneg (by positivity) hΔ0
  have htot : ∀ (X Y Z : ℝ), |2 * X - Y - Z| ≤ 2 * |X| + |Y| + |Z| := by
    intro X Y Z
    have h2X : |2 * X| = 2 * |X| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub (2 * X - Y) Z, abs_sub (2 * X) Y]
  have hgoal_rw : (200000 * M ^ 7) * Δ = 200000 * (M ^ 7 * Δ) := by ring
  rw [hgoal_rw]
  linarith [htot (∑ α : Fin 4,
      ((dΓ1 α α ν μ - dΓ1₀ α α ν μ) - (dΓ1 ν α α μ - dΓ1₀ ν α α μ) +
        ∑ κ : Fin 4,
          ((Γ α α κ * Γ κ ν μ - Γ₀ α α κ * Γ₀ κ ν μ) -
           (Γ α ν κ * Γ κ α μ - Γ₀ α ν κ * Γ₀ κ α μ))))
    (∑ ρ : Fin 4, (A μ ρ * dH1 ν ρ - A₀ μ ρ * dH1₀ ν ρ))
    (∑ ρ : Fin 4, (A ν ρ * dH1 μ ρ - A₀ ν ρ * dH1₀ μ ρ))]

/-! #### 4D. Backward causal-cone energy Grönwall uniqueness and trapped-surface transfer -/

private def boxIntegral3 (L : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x₁ in -L..L, ∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃

private lemma boxIntegral3_zero (L : ℝ) :
    boxIntegral3 L (fun _ _ _ => 0) = 0 := by
  simp [boxIntegral3]

private lemma boxIntegral3_const_mul (L C : ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    boxIntegral3 L (fun x₁ x₂ x₃ => C * f x₁ x₂ x₃) = C * boxIntegral3 L f := by
  simp only [boxIntegral3, intervalIntegral.integral_const_mul]

private lemma boxIntegral3_add {L : ℝ} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    boxIntegral3 L (fun x₁ x₂ x₃ => f x₁ x₂ x₃ + g x₁ x₂ x₃) =
      boxIntegral3 L f + boxIntegral3 L g := by
  unfold boxIntegral3
  have hf3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, f p.1 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => f p.1 p.2 x₃)
      (hf.comp (Continuous.prodMk continuous_fst.fst
        (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
  have hg3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, g p.1 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => g p.1 p.2 x₃)
      (hg.comp (Continuous.prodMk continuous_fst.fst
        (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
  have hf2 : Continuous (fun x₁ : ℝ => ∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₁ : ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, f x₁ x₂ x₃) hf3 (-L) L
  have hg2 : Continuous (fun x₁ : ℝ => ∫ x₂ in -L..L, ∫ x₃ in -L..L, g x₁ x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₁ : ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, g x₁ x₂ x₃) hg3 (-L) L
  have hstep3 : ∀ x₁ x₂ : ℝ,
      (∫ x₃ in -L..L, (f x₁ x₂ x₃ + g x₁ x₂ x₃)) =
        (∫ x₃ in -L..L, f x₁ x₂ x₃) + (∫ x₃ in -L..L, g x₁ x₂ x₃) := by
    intro x₁ x₂
    have hfx : Continuous (f x₁ x₂) :=
      hf.comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))
    have hgx : Continuous (g x₁ x₂) :=
      hg.comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))
    exact intervalIntegral.integral_add (hfx.intervalIntegrable _ _) (hgx.intervalIntegrable _ _)
  simp_rw [hstep3]
  have hstep2 : ∀ x₁ : ℝ,
      (∫ x₂ in -L..L, ((∫ x₃ in -L..L, f x₁ x₂ x₃) + (∫ x₃ in -L..L, g x₁ x₂ x₃))) =
        (∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃) +
        (∫ x₂ in -L..L, ∫ x₃ in -L..L, g x₁ x₂ x₃) := by
    intro x₁
    have hfx : Continuous (fun x₂ => ∫ x₃ in -L..L, f x₁ x₂ x₃) :=
      hf3.comp (Continuous.prodMk continuous_const continuous_id)
    have hgx : Continuous (fun x₂ => ∫ x₃ in -L..L, g x₁ x₂ x₃) :=
      hg3.comp (Continuous.prodMk continuous_const continuous_id)
    exact intervalIntegral.integral_add (hfx.intervalIntegrable _ _) (hgx.intervalIntegrable _ _)
  simp_rw [hstep2]
  exact intervalIntegral.integral_add (hf2.intervalIntegrable _ _) (hg2.intervalIntegrable _ _)

private lemma boxIntegral3_finset_sum {ι : Type*} (s : Finset ι) {L : ℝ}
    {f : ι → ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (fun p : ℝ × ℝ × ℝ => f i p.1 p.2.1 p.2.2)) :
    boxIntegral3 L (fun x₁ x₂ x₃ => ∑ i ∈ s, f i x₁ x₂ x₃) =
      ∑ i ∈ s, boxIntegral3 L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxIntegral3_zero]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun p : ℝ × ℝ × ℝ => ∑ i ∈ s, f i p.1 p.2.1 p.2.2) :=
      continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [boxIntegral3_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma boxIntegral3_mono {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    (hle : ∀ x₁ x₂ x₃ : ℝ, f x₁ x₂ x₃ ≤ g x₁ x₂ x₃) :
    boxIntegral3 L f ≤ boxIntegral3 L g := by
  unfold boxIntegral3
  have hLL : -L ≤ L := by linarith
  have hf3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, f p.1 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => f p.1 p.2 x₃)
      (hf.comp (Continuous.prodMk continuous_fst.fst
        (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
  have hg3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, g p.1 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => g p.1 p.2 x₃)
      (hg.comp (Continuous.prodMk continuous_fst.fst
        (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
  have hf2 : Continuous (fun x₁ : ℝ => ∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₁ : ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, f x₁ x₂ x₃) hf3 (-L) L
  have hg2 : Continuous (fun x₁ : ℝ => ∫ x₂ in -L..L, ∫ x₃ in -L..L, g x₁ x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₁ : ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, g x₁ x₂ x₃) hg3 (-L) L
  have hle3 : ∀ x₁ x₂ : ℝ, (∫ x₃ in -L..L, f x₁ x₂ x₃) ≤ ∫ x₃ in -L..L, g x₁ x₂ x₃ := by
    intro x₁ x₂
    have hfx : Continuous (f x₁ x₂) :=
      hf.comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))
    have hgx : Continuous (g x₁ x₂) :=
      hg.comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id))
    exact intervalIntegral.integral_mono_on hLL
      (hfx.intervalIntegrable _ _) (hgx.intervalIntegrable _ _) (fun x₃ _ => hle x₁ x₂ x₃)
  have hle2 : ∀ x₁ : ℝ,
      (∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃) ≤
        ∫ x₂ in -L..L, ∫ x₃ in -L..L, g x₁ x₂ x₃ := by
    intro x₁
    have hfx : Continuous (fun x₂ => ∫ x₃ in -L..L, f x₁ x₂ x₃) :=
      hf3.comp (Continuous.prodMk continuous_const continuous_id)
    have hgx : Continuous (fun x₂ => ∫ x₃ in -L..L, g x₁ x₂ x₃) :=
      hg3.comp (Continuous.prodMk continuous_const continuous_id)
    exact intervalIntegral.integral_mono_on hLL
      (hfx.intervalIntegrable _ _) (hgx.intervalIntegrable _ _) (fun x₂ _ => hle3 x₁ x₂)
  exact intervalIntegral.integral_mono_on hLL
    (hf2.intervalIntegrable _ _) (hg2.intervalIntegrable _ _) (fun x₁ _ => hle2 x₁)

private lemma boxIntegral3_nonneg {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hnn : ∀ x₁ x₂ x₃ : ℝ, 0 ≤ f x₁ x₂ x₃) :
    0 ≤ boxIntegral3 L f := by
  rw [← boxIntegral3_zero L]
  exact boxIntegral3_mono hL continuous_const hf hnn

private lemma boxIntegral3_eq_zero_of_nonneg {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2))
    (hnn : ∀ x₁ x₂ x₃ : ℝ, 0 ≤ f x₁ x₂ x₃)
    (hzero : boxIntegral3 L f = 0) :
    ∀ x₁ ∈ Icc (-L) L, ∀ x₂ ∈ Icc (-L) L, ∀ x₃ ∈ Icc (-L) L, f x₁ x₂ x₃ = 0 := by
  have hLL : -L < L := by linarith
  have hLL_le : -L ≤ L := le_of_lt hLL
  have hf3 : Continuous (fun p : ℝ × ℝ => ∫ x₃ in -L..L, f p.1 p.2 x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₃ : ℝ) => f p.1 p.2 x₃)
      (hf.comp (Continuous.prodMk continuous_fst.fst
        (Continuous.prodMk continuous_fst.snd continuous_snd))) (-L) L
  have hf2 : Continuous (fun x₁ : ℝ => ∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₁ : ℝ) (x₂ : ℝ) => ∫ x₃ in -L..L, f x₁ x₂ x₃) hf3 (-L) L
  have hnn3 : ∀ x₁ x₂ : ℝ, 0 ≤ ∫ x₃ in -L..L, f x₁ x₂ x₃ := fun x₁ x₂ =>
    intervalIntegral.integral_nonneg hLL_le fun x₃ _ => hnn x₁ x₂ x₃
  have hnn2 : ∀ x₁ : ℝ, 0 ≤ ∫ x₂ in -L..L, ∫ x₃ in -L..L, f x₁ x₂ x₃ := fun x₁ =>
    intervalIntegral.integral_nonneg hLL_le fun x₂ _ => hnn3 x₁ x₂
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃
  have hz2 : (∫ y₂ in -L..L, ∫ y₃ in -L..L, f x₁ y₂ y₃) = 0 :=
    eq_zero_of_intervalIntegral_eq_zero_of_continuous_nonneg hLL hf2
      (fun y₁ _ => hnn2 y₁) hzero x₁ hx₁
  have hz3 : (∫ y₃ in -L..L, f x₁ x₂ y₃) = 0 :=
    eq_zero_of_intervalIntegral_eq_zero_of_continuous_nonneg hLL
      (hf3.comp (Continuous.prodMk continuous_const continuous_id))
      (fun y₂ _ => hnn3 x₁ y₂) hz2 x₂ hx₂
  exact eq_zero_of_intervalIntegral_eq_zero_of_continuous_nonneg hLL
    (hf.comp (Continuous.prodMk continuous_const (Continuous.prodMk continuous_const continuous_id)))
    (fun y₃ _ => hnn x₁ x₂ y₃) hz3 x₃ hx₃

private lemma cutoff_mul_calculus4
    {Φ : SpacetimePt4 → ℝ} (hΦ_cont : Continuous Φ)
    (hΦ_diff : ∀ q : SpacetimePt4, DifferentiableAt ℝ Φ q)
    (hdΦ_cont : ∀ α : Fin 4, Continuous (pderivE4 α Φ))
    {V : Set SpacetimePt4} (hV : IsOpen V)
    {τ₀ τ₁ : ℝ}
    (hcov : ∀ q : SpacetimePt4, q 0 ∈ Icc τ₀ τ₁ → 0 ≤ Φ q → q ∈ V)
    {f : SpacetimePt4 → ℝ}
    (hf_diff : ∀ q ∈ V, DifferentiableAt ℝ f q)
    (hdf_cont : ∀ α : Fin 4, ContinuousOn (pderivE4 α f) V) :
    let W : SpacetimePt4 → ℝ := fun q => coneCutoff (Φ q)
    let dW : Fin 4 → SpacetimePt4 → ℝ := fun α q => coneCutoffDeriv (Φ q) * pderivE4 α Φ q
    Continuous (fun p : ↥(Icc τ₀ τ₁) × ℝ × ℝ × ℝ =>
      W (mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) *
        f (mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2))) ∧
    (∀ α : Fin 4,
      Continuous (fun p : ↥(Icc τ₀ τ₁) × ℝ × ℝ × ℝ =>
        W (mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) *
          pderivE4 α f (mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) +
        dW α (mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) *
          f (mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2))) ∧
      ∀ q : SpacetimePt4, q 0 ∈ Icc τ₀ τ₁ →
        HasDerivAt (fun s : ℝ => W (q + s • basisE4 α) * f (q + s • basisE4 α))
          (W q * pderivE4 α f q + dW α q * f q) 0) := by
  intro W dW
  have hΨ_cont : Continuous (fun p : ↥(Icc τ₀ τ₁) × ℝ × ℝ × ℝ =>
      mkSpacetimePt4 p.1.1 (mkVec3Coord p.2.1 p.2.2.1 p.2.2.2)) :=
    continuous_mkSpacetimeCoord.comp (Continuous.prodMk continuous_fst.subtype_val continuous_snd)
  have hW_cont : Continuous W := continuous_coneCutoff.comp hΦ_cont
  have hdW_cont : ∀ α : Fin 4, Continuous (dW α) := fun α =>
    (continuous_coneCutoffDeriv.comp hΦ_cont).mul (hdΦ_cont α)
  have hV_out_open : IsOpen {r : SpacetimePt4 | Φ r < 0} := isOpen_lt hΦ_cont continuous_const
  have hWf_contAt : ∀ q : SpacetimePt4, q 0 ∈ Icc τ₀ τ₁ →
      ContinuousAt (fun r => W r * f r) q := by
    intro q hq0
    by_cases hΦq : 0 ≤ Φ q
    · exact hW_cont.continuousAt.mul (hf_diff q (hcov q hq0 hΦq)).continuousAt
    · push Not at hΦq
      have hev : (fun r => W r * f r) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hV_out_open.mem_nhds hΦq] with r hr
        have hWr : W r = 0 := coneCutoff_eq_zero_of_le_zero (le_of_lt hr)
        simp [hWr]
      exact continuousAt_const.congr hev.symm
  have hdWf_contAt : ∀ (α : Fin 4) (q : SpacetimePt4), q 0 ∈ Icc τ₀ τ₁ →
      ContinuousAt (fun r => W r * pderivE4 α f r + dW α r * f r) q := by
    intro α q hq0
    by_cases hΦq : 0 ≤ Φ q
    · have hqV : q ∈ V := hcov q hq0 hΦq
      exact (hW_cont.continuousAt.mul ((hdf_cont α).continuousAt (hV.mem_nhds hqV))).add
        ((hdW_cont α).continuousAt.mul (hf_diff q hqV).continuousAt)
    · push Not at hΦq
      have hev : (fun r => W r * pderivE4 α f r + dW α r * f r) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hV_out_open.mem_nhds hΦq] with r hr
        have hr_lt : Φ r < 0 := hr
        have hWr : W r = 0 := coneCutoff_eq_zero_of_le_zero (le_of_lt hr_lt)
        have hdWr : coneCutoffDeriv (Φ r) = 0 := by
          simp [coneCutoffDeriv, not_lt.mpr (le_of_lt hr_lt)]
        simp [dW, hWr, hdWr]
      exact continuousAt_const.congr hev.symm
  refine ⟨continuous_iff_continuousAt.mpr fun p =>
      (hWf_contAt _ (by simp [p.1.2])).comp hΨ_cont.continuousAt,
    fun α => ⟨continuous_iff_continuousAt.mpr fun p =>
      (hdWf_contAt α _ (by simp [p.1.2])).comp hΨ_cont.continuousAt, ?_⟩⟩
  intro q hq0
  by_cases hΦq : 0 ≤ Φ q
  · have hqV : q ∈ V := hcov q hq0 hΦq
    have hq0_add : q + (0 : ℝ) • basisE4 α = q := by simp
    have hdΦ_line : HasDerivAt (fun s : ℝ => Φ (q + s • basisE4 α)) (pderivE4 α Φ q) 0 := by
      simpa [hq0_add] using hasDerivAt_line_basisE4 q α 0 (by simpa [hq0_add] using hΦ_diff q)
    have hcut_at : HasDerivAt coneCutoff (coneCutoffDeriv (Φ q)) (Φ (q + (0 : ℝ) • basisE4 α)) := by
      rw [hq0_add]; exact hasDerivAt_coneCutoff (Φ q)
    have hdW_line : HasDerivAt (fun s : ℝ => W (q + s • basisE4 α)) (dW α q) 0 := by
      simpa [W, dW, Function.comp_def] using hcut_at.comp (0 : ℝ) hdΦ_line
    have hdf_line : HasDerivAt (fun s : ℝ => f (q + s • basisE4 α)) (pderivE4 α f q) 0 := by
      simpa [hq0_add] using hasDerivAt_line_basisE4 q α 0 (by simpa [hq0_add] using hf_diff q hqV)
    have hprod : HasDerivAt
        (fun s : ℝ => W (q + s • basisE4 α) * f (q + s • basisE4 α))
        (dW α q * f (q + (0 : ℝ) • basisE4 α) +
          W (q + (0 : ℝ) • basisE4 α) * pderivE4 α f q) 0 :=
      hdW_line.mul hdf_line
    rw [hq0_add, add_comm] at hprod
    exact hprod
  · push Not at hΦq
    have hline_cont : Continuous (fun s : ℝ => q + s • basisE4 α) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : (fun s : ℝ => W (q + s • basisE4 α) * f (q + s • basisE4 α)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => 0 := by
      have hmem : {r : SpacetimePt4 | Φ r < 0} ∈ 𝓝 (q + (0 : ℝ) • basisE4 α) := by
        simpa using hV_out_open.mem_nhds hΦq
      filter_upwards [hline_cont.continuousAt.eventually hmem] with s hs
      have hWs : W (q + s • basisE4 α) = 0 := coneCutoff_eq_zero_of_le_zero (le_of_lt hs)
      simp [hWs]
    have hWq : W q = 0 := coneCutoff_eq_zero_of_le_zero (le_of_lt hΦq)
    have hdWq : coneCutoffDeriv (Φ q) = 0 := by
      simp [coneCutoffDeriv, not_lt.mpr (le_of_lt hΦq)]
    have hval : W q * pderivE4 α f q + dW α q * f q = 0 := by simp [dW, hWq, hdWq]
    rw [hval]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev

private def regSpatialSq4 (ε_reg : ℝ) (x_star : Vec3) (q : SpacetimePt4) : ℝ :=
  ε_reg ^ 2 + ((q 1 - x_star 0) ^ 2 + (q 2 - x_star 1) ^ 2 + (q 3 - x_star 2) ^ 2)

private def regSpatial4 (ε_reg : ℝ) (x_star : Vec3) (q : SpacetimePt4) : ℝ :=
  Real.sqrt (regSpatialSq4 ε_reg x_star q)

private def conePhi (r₀ T_star slack : ℝ) (x_star : Vec3) (q : SpacetimePt4) : ℝ :=
  (slack / 4 + r₀ * (Real.exp (-(q 0 / r₀)) - Real.exp (-(T_star / r₀))) +
    (slack / (4 * (T_star + 1))) * (T_star - q 0)) -
  regSpatial4 (slack / 16) x_star q

private lemma regSpatialSq4_pos {ε_reg : ℝ} (hε : 0 < ε_reg) (x_star : Vec3) (q : SpacetimePt4) :
    0 < regSpatialSq4 ε_reg x_star q := by
  unfold regSpatialSq4
  positivity

private lemma regSpatial4_pos {ε_reg : ℝ} (hε : 0 < ε_reg) (x_star : Vec3) (q : SpacetimePt4) :
    0 < regSpatial4 ε_reg x_star q :=
  Real.sqrt_pos.mpr (regSpatialSq4_pos hε x_star q)

private lemma norm_sub_le_regSpatial4 (ε_reg : ℝ) (x_star : Vec3) (q : SpacetimePt4) :
    ‖spatialPart4 q - x_star‖ ≤ regSpatial4 ε_reg x_star q := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hc0 : (spatialPart4 q - x_star) 0 = q 1 - x_star 0 := rfl
  have hc1 : (spatialPart4 q - x_star) 1 = q 2 - x_star 1 := rfl
  have hc2 : (spatialPart4 q - x_star) 2 = q 3 - x_star 2 := rfl
  rw [hc0, hc1, hc2]
  unfold regSpatialSq4
  linarith [sq_nonneg ε_reg]

private lemma conePhi_apex_pos {r₀ T_star slack : ℝ} (hslack : 0 < slack)
    {x_star : Vec3} {q_star : SpacetimePt4}
    (hT : q_star 0 = T_star) (hx : spatialPart4 q_star = x_star) :
    0 < conePhi r₀ T_star slack x_star q_star := by
  have h1 : q_star 1 = x_star 0 := by rw [← hx]; rfl
  have h2 : q_star 2 = x_star 1 := by rw [← hx]; rfl
  have h3 : q_star 3 = x_star 2 := by rw [← hx]; rfl
  have hreg : regSpatial4 (slack / 16) x_star q_star = slack / 16 := by
    unfold regSpatial4 regSpatialSq4
    rw [h1, h2, h3]
    have h0 : (slack / 16) ^ 2 + ((x_star 0 - x_star 0) ^ 2 +
        (x_star 1 - x_star 1) ^ 2 + (x_star 2 - x_star 2) ^ 2) = (slack / 16) ^ 2 := by ring
    rw [h0, Real.sqrt_sq (by linarith)]
  unfold conePhi
  rw [hT, hreg]
  linarith

private lemma conePhi_mono_time {r₀ T_star slack : ℝ} (hr₀ : 0 < r₀)
    (hT_pos : 0 ≤ T_star) (hslack : 0 ≤ slack)
    (x_star : Vec3) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) (x : Vec3) :
    conePhi r₀ T_star slack x_star (mkSpacetimePt4 τ₂ x) ≤
      conePhi r₀ T_star slack x_star (mkSpacetimePt4 τ₁ x) := by
  have hreg_eq : regSpatial4 (slack / 16) x_star (mkSpacetimePt4 τ₂ x) =
      regSpatial4 (slack / 16) x_star (mkSpacetimePt4 τ₁ x) := rfl
  unfold conePhi
  rw [hreg_eq]
  simp only [mkSpacetimePt4_zero]
  have hexp : Real.exp (-(τ₂ / r₀)) ≤ Real.exp (-(τ₁ / r₀)) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hτ (le_of_lt hr₀)))
  have hrmul : r₀ * (Real.exp (-(τ₂ / r₀)) - Real.exp (-(T_star / r₀))) ≤
      r₀ * (Real.exp (-(τ₁ / r₀)) - Real.exp (-(T_star / r₀))) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hr₀)
  have hη_nonneg : 0 ≤ slack / (4 * (T_star + 1)) := by positivity
  have hlin : (slack / (4 * (T_star + 1))) * (T_star - τ₂) ≤
      (slack / (4 * (T_star + 1))) * (T_star - τ₁) :=
    mul_le_mul_of_nonneg_left (by linarith) hη_nonneg
  linarith

private lemma conePhi_radial_pos {r₀ T_star slack : ℝ} (hr₀ : 0 < r₀)
    (hT_pos : 0 ≤ T_star) (hslack : 0 < slack)
    {x_star : Vec3} {q : SpacetimePt4}
    (hq0 : q 0 ≤ T_star) (hΦ : 0 ≤ conePhi r₀ T_star slack x_star q)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < conePhi r₀ T_star slack x_star
      (mkSpacetimePt4 (q 0) ((1 - lam) • spatialPart4 q + lam • x_star)) := by
  let x := spatialPart4 q
  let x_lam := (1 - lam) • x + lam • x_star
  by_cases hxeq : x = x_star
  · have hxl : x_lam = x_star := by
      dsimp [x_lam]; rw [hxeq, ← add_smul]; simp
    have h1 := conePhi_mono_time hr₀ hT_pos (le_of_lt hslack) x_star hq0 x_star
    have hapex := conePhi_apex_pos (r₀ := r₀) (T_star := T_star) (x_star := x_star) hslack
      (q_star := mkSpacetimePt4 T_star x_star)
      (mkSpacetimePt4_zero T_star x_star) (spatialPart4_mkSpacetimePt4 T_star x_star)
    change 0 < conePhi r₀ T_star slack x_star (mkSpacetimePt4 (q 0) x_lam)
    rw [hxl]
    exact lt_of_lt_of_le hapex h1
  · have hS_pos : 0 < (q 1 - x_star 0) ^ 2 + (q 2 - x_star 1) ^ 2 + (q 3 - x_star 2) ^ 2 := by
      have hne : ‖x - x_star‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxeq)
      have hsq_pos : 0 < ‖x - x_star‖ ^ 2 := sq_pos_of_ne_zero hne
      rw [EuclideanSpace.norm_sq_eq] at hsq_pos
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq_pos
      exact hsq_pos
    have hc_eq : ∀ i : Fin 3, x_lam i - x_star i = (1 - lam) * (x i - x_star i) := by
      intro i
      change ((1 - lam) * x i + lam * x_star i) - x_star i = (1 - lam) * (x i - x_star i)
      ring
    have hreg_lt : regSpatial4 (slack / 16) x_star (mkSpacetimePt4 (q 0) x_lam) <
        regSpatial4 (slack / 16) x_star q := by
      apply Real.sqrt_lt_sqrt (le_of_lt (regSpatialSq4_pos (by positivity) x_star _))
      unfold regSpatialSq4
      have h01 : mkSpacetimePt4 (q 0) x_lam 1 - x_star 0 = (1 - lam) * (q 1 - x_star 0) := hc_eq 0
      have h02 : mkSpacetimePt4 (q 0) x_lam 2 - x_star 1 = (1 - lam) * (q 2 - x_star 1) := hc_eq 1
      have h03 : mkSpacetimePt4 (q 0) x_lam 3 - x_star 2 = (1 - lam) * (q 3 - x_star 2) := hc_eq 2
      rw [h01, h02, h03]
      have hfac : ((1 - lam) * (q 1 - x_star 0)) ^ 2 + ((1 - lam) * (q 2 - x_star 1)) ^ 2 +
          ((1 - lam) * (q 3 - x_star 2)) ^ 2 =
          (1 - lam) ^ 2 * ((q 1 - x_star 0) ^ 2 + (q 2 - x_star 1) ^ 2 + (q 3 - x_star 2) ^ 2) := by
        ring
      rw [hfac]
      have hlam_sq : (1 - lam) ^ 2 < 1 := by nlinarith
      have hmul_lt := mul_lt_of_lt_one_left hS_pos hlam_sq
      linarith
    unfold conePhi at hΦ ⊢
    simp only [mkSpacetimePt4_zero]
    linarith

private lemma conePhi_nonneg_subset_DoD {r₀ T_star : ℝ} (hr₀ : 0 < r₀) (hT : 0 ≤ T_star)
    {x_star : Vec3}
    (hcone : ‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))) < (126 / 125 : ℝ) * r₀)
    {q : SpacetimePt4} (hq0 : 0 ≤ q 0) (_hqT : q 0 ≤ T_star)
    (hΦ : 0 ≤ conePhi r₀ T_star
      ((126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))) x_star q) :
    q ∈ kasnerWaveFutureDoD4 r₀ ∧ ‖spatialPart4 q‖ < (126 / 125 : ℝ) * r₀ := by
  set slack := (126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))
  have hslack_pos : 0 < slack := sub_pos.mpr hcone
  have hnorm_sub : ‖spatialPart4 q - x_star‖ ≤
      slack / 4 + r₀ * (Real.exp (-(q 0 / r₀)) - Real.exp (-(T_star / r₀))) +
        (slack / (4 * (T_star + 1))) * (T_star - q 0) := by
    have h1 := norm_sub_le_regSpatial4 (slack / 16) x_star q
    unfold conePhi at hΦ
    linarith
  have hη_bd : (slack / (4 * (T_star + 1))) * (T_star - q 0) ≤ slack / 4 := by
    have hpos_den : 0 < 4 * (T_star + 1) := by linarith
    have hsub_le : T_star - q 0 ≤ T_star + 1 := by linarith
    calc (slack / (4 * (T_star + 1))) * (T_star - q 0)
        ≤ (slack / (4 * (T_star + 1))) * (T_star + 1) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = slack / 4 := by field_simp [show T_star + 1 ≠ 0 by linarith]
  have htri : ‖spatialPart4 q‖ ≤ ‖x_star‖ + ‖spatialPart4 q - x_star‖ := by
    calc ‖spatialPart4 q‖ = ‖x_star + (spatialPart4 q - x_star)‖ := by abel_nf
      _ ≤ ‖x_star‖ + ‖spatialPart4 q - x_star‖ := norm_add_le _ _
  have htot : ‖spatialPart4 q‖ + r₀ * (1 - Real.exp (-(q 0 / r₀))) < (126 / 125 : ℝ) * r₀ := by
    have hcancel : ‖x_star‖ + (slack / 4 +
        r₀ * (Real.exp (-(q 0 / r₀)) - Real.exp (-(T_star / r₀))) + slack / 4) +
        r₀ * (1 - Real.exp (-(q 0 / r₀))) = (126 / 125 : ℝ) * r₀ - slack / 2 := by
      dsimp [slack]; ring
    linarith
  have hexp_le1 : Real.exp (-(q 0 / r₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hq0 (le_of_lt hr₀)))
  have hr_nonneg : 0 ≤ r₀ * (1 - Real.exp (-(q 0 / r₀))) :=
    mul_nonneg (le_of_lt hr₀) (by linarith)
  exact ⟨⟨hq0, htot⟩, by linarith⟩

private lemma hasFDerivAt_and_pderiv_conePhi
    {r₀ T_star slack : ℝ} (hr₀ : 0 < r₀) (_hT : 0 ≤ T_star) (hslack : 0 < slack)
    (x_star : Vec3) :
    let Φ := conePhi r₀ T_star slack x_star
    let η := slack / (4 * (T_star + 1))
    let ε_reg := slack / 16
    Continuous Φ ∧
    (∀ q : SpacetimePt4, DifferentiableAt ℝ Φ q) ∧
    (∀ q : SpacetimePt4, pderivE4 0 Φ q = -(Real.exp (-(q 0 / r₀)) + η)) ∧
    (∀ (i : Fin 3) (q : SpacetimePt4),
      pderivE4 i.succ Φ q = -((spatialPart4 q i - x_star i) / regSpatial4 ε_reg x_star q)) ∧
    (∀ α : Fin 4, Continuous (pderivE4 α Φ)) ∧
    (∀ q : SpacetimePt4,
      ((spatialPart4 q 0 - x_star 0) / regSpatial4 ε_reg x_star q) ^ 2 +
      ((spatialPart4 q 1 - x_star 1) / regSpatial4 ε_reg x_star q) ^ 2 +
      ((spatialPart4 q 2 - x_star 2) / regSpatial4 ε_reg x_star q) ^ 2 ≤ 1) := by
  intro Φ η ε_reg
  have hε_pos : 0 < ε_reg := by dsimp [ε_reg]; positivity
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hd_all : ∀ q : SpacetimePt4,
      HasFDerivAt Φ
        ((-(Real.exp (-(q 0 / r₀)) + η)) • coordCLM4 0 -
          ((q 1 - x_star 0) / regSpatial4 ε_reg x_star q) • coordCLM4 1 -
          ((q 2 - x_star 1) / regSpatial4 ε_reg x_star q) • coordCLM4 2 -
          ((q 3 - x_star 2) / regSpatial4 ε_reg x_star q) • coordCLM4 3) q := by
    intro q
    have hd_arg : HasFDerivAt (fun r : SpacetimePt4 => -(coordCLM4 0 r / r₀))
        ((-(1 / r₀)) • coordCLM4 0) q := by
      have h1 : (fun r : SpacetimePt4 => -(coordCLM4 0 r / r₀)) =
          fun r => (-(1 / r₀)) * coordCLM4 0 r := by ext r; ring
      rw [h1]; exact (coordCLM4 0).hasFDerivAt.const_mul _
    have hd_exp : HasFDerivAt
        (fun r : SpacetimePt4 => slack / 4 +
          r₀ * (Real.exp (-(r 0 / r₀)) - Real.exp (-(T_star / r₀))) + η * (T_star - r 0))
        ((-(Real.exp (-(q 0 / r₀)) + η)) • coordCLM4 0) q := by
      have he : HasFDerivAt
          (fun r : SpacetimePt4 => Real.exp (-(r 0 / r₀)) - Real.exp (-(T_star / r₀)))
          (Real.exp (-(q 0 / r₀)) • ((-(1 / r₀)) • coordCLM4 0)) q :=
        ((Real.hasDerivAt_exp (-(q 0 / r₀))).comp_hasFDerivAt q hd_arg).sub_const
          (Real.exp (-(T_star / r₀)))
      have he_r : HasFDerivAt
          (fun r : SpacetimePt4 => r₀ * (Real.exp (-(r 0 / r₀)) - Real.exp (-(T_star / r₀))))
          (r₀ • (Real.exp (-(q 0 / r₀)) • ((-(1 / r₀)) • coordCLM4 0))) q :=
        he.const_mul r₀
      have hlin : HasFDerivAt (fun r : SpacetimePt4 => η * (T_star - r 0))
          (-(η • coordCLM4 0)) q := by
        have h1 := ((hasFDerivAt_const T_star q).sub (coordCLM4 0).hasFDerivAt).const_mul η
        exact h1.congr_fderiv (by ext v; simp [_root_.smul_apply])
      have htot : HasFDerivAt
          (fun r : SpacetimePt4 => slack / 4 +
            r₀ * (Real.exp (-(r 0 / r₀)) - Real.exp (-(T_star / r₀))) + η * (T_star - r 0))
          (0 + r₀ • (Real.exp (-(q 0 / r₀)) • ((-(1 / r₀)) • coordCLM4 0)) +
            (-(η • coordCLM4 0))) q :=
        ((hasFDerivAt_const (slack / 4) q).add he_r).add hlin
      exact htot.congr_fderiv (by
        ext v
        simp only [_root_.add_apply, _root_.zero_apply, _root_.neg_apply, _root_.smul_apply,
          coordCLM4_apply, smul_eq_mul]
        field_simp [hr_ne]
        ring)
    have hd_sq_i : ∀ (μ : Fin 4) (c₀ : ℝ),
        HasFDerivAt (fun r : SpacetimePt4 => (r μ - c₀) ^ 2)
          ((2 * (q μ - c₀)) • coordCLM4 μ) q := by
      intro μ c₀
      have hsub : HasFDerivAt (fun r : SpacetimePt4 => coordCLM4 μ r - c₀) (coordCLM4 μ) q := by
        simpa using (coordCLM4 μ).hasFDerivAt.sub_const c₀
      have hp := (hasDerivAt_pow 2 (q μ - c₀)).comp_hasFDerivAt q hsub
      have hp' : HasFDerivAt (fun r : SpacetimePt4 => (r μ - c₀) ^ 2)
          ((2 * (q μ - c₀) ^ (2 - 1)) • coordCLM4 μ) q := hp
      exact hp'.congr_fderiv (by ext v; simp [coordCLM4_apply])
    have hd_S : HasFDerivAt (regSpatialSq4 ε_reg x_star)
        ((2 * (q 1 - x_star 0)) • coordCLM4 1 +
         (2 * (q 2 - x_star 1)) • coordCLM4 2 +
         (2 * (q 3 - x_star 2)) • coordCLM4 3) q := by
      have hfn : regSpatialSq4 ε_reg x_star =
          fun r : SpacetimePt4 =>
            ((ε_reg ^ 2 + (r 1 - x_star 0) ^ 2) + (r 2 - x_star 1) ^ 2) +
              (r 3 - x_star 2) ^ 2 := by
        ext r; unfold regSpatialSq4; ring
      rw [hfn]
      have hsum := (((hasFDerivAt_const (ε_reg ^ 2) q).add (hd_sq_i 1 (x_star 0))).add
        (hd_sq_i 2 (x_star 1))).add (hd_sq_i 3 (x_star 2))
      exact hsum.congr_fderiv (by ext v; simp)
    have hS_pos : 0 < regSpatialSq4 ε_reg x_star q := regSpatialSq4_pos hε_pos x_star q
    have hR_pos : 0 < regSpatial4 ε_reg x_star q := regSpatial4_pos hε_pos x_star q
    have hd_reg : HasFDerivAt (regSpatial4 ε_reg x_star)
        (((q 1 - x_star 0) / regSpatial4 ε_reg x_star q) • coordCLM4 1 +
         ((q 2 - x_star 1) / regSpatial4 ε_reg x_star q) • coordCLM4 2 +
         ((q 3 - x_star 2) / regSpatial4 ε_reg x_star q) • coordCLM4 3) q := by
      have hs : HasFDerivAt (regSpatial4 ε_reg x_star)
          ((1 / (2 * Real.sqrt (regSpatialSq4 ε_reg x_star q))) •
            ((2 * (q 1 - x_star 0)) • coordCLM4 1 +
             (2 * (q 2 - x_star 1)) • coordCLM4 2 +
             (2 * (q 3 - x_star 2)) • coordCLM4 3)) q :=
        (Real.hasDerivAt_sqrt (ne_of_gt hS_pos)).comp_hasFDerivAt q hd_S
      exact hs.congr_fderiv (by
        ext v
        have hR_def : Real.sqrt (regSpatialSq4 ε_reg x_star q) = regSpatial4 ε_reg x_star q := rfl
        rw [hR_def]
        simp only [_root_.add_apply, _root_.smul_apply, coordCLM4_apply, smul_eq_mul]
        field_simp [ne_of_gt hR_pos])
    have hd_Φ : HasFDerivAt Φ
        ((-(Real.exp (-(q 0 / r₀)) + η)) • coordCLM4 0 -
          (((q 1 - x_star 0) / regSpatial4 ε_reg x_star q) • coordCLM4 1 +
           ((q 2 - x_star 1) / regSpatial4 ε_reg x_star q) • coordCLM4 2 +
           ((q 3 - x_star 2) / regSpatial4 ε_reg x_star q) • coordCLM4 3)) q :=
      hd_exp.sub hd_reg
    exact hd_Φ.congr_fderiv (by
      ext v
      simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring)
  have hcont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun q => (hd_all q).differentiableAt.continuousAt
  have hpd0 : ∀ q : SpacetimePt4, pderivE4 0 Φ q = -(Real.exp (-(q 0 / r₀)) + η) := by
    intro q; unfold pderivE4; rw [(hd_all q).fderiv]
    simp [coordCLM4_apply, basisE4_apply]
  have hpdi : ∀ (i : Fin 3) (q : SpacetimePt4),
      pderivE4 i.succ Φ q = -((spatialPart4 q i - x_star i) / regSpatial4 ε_reg x_star q) := by
    intro i q; unfold pderivE4; rw [(hd_all q).fderiv]
    fin_cases i <;> simp [coordCLM4_apply, basisE4_apply, spatialPart4]
  have hreg_cont : Continuous (regSpatial4 ε_reg x_star) := by
    unfold regSpatial4 regSpatialSq4
    refine Real.continuous_sqrt.comp (continuous_const.add ?_)
    exact ((((coordCLM4 1).continuous.sub continuous_const).pow 2).add
      (((coordCLM4 2).continuous.sub continuous_const).pow 2)).add
      (((coordCLM4 3).continuous.sub continuous_const).pow 2)
  have hd_cont : ∀ α : Fin 4, Continuous (pderivE4 α Φ) := by
    intro α
    fin_cases α
    · change Continuous (pderivE4 0 Φ)
      have hfn : pderivE4 0 Φ = fun q => -(Real.exp (-(coordCLM4 0 q / r₀)) + η) := by
        ext q; exact hpd0 q
      rw [hfn]
      exact ((Real.continuous_exp.comp (((coordCLM4 0).continuous.div_const r₀).neg)).add
        continuous_const).neg
    · change Continuous (pderivE4 1 Φ)
      have hfn : pderivE4 1 Φ =
          fun q => -((coordCLM4 1 q - x_star 0) / regSpatial4 ε_reg x_star q) := by
        ext q; exact hpdi 0 q
      rw [hfn]
      exact (((coordCLM4 1).continuous.sub continuous_const).div hreg_cont
        fun q => ne_of_gt (regSpatial4_pos hε_pos x_star q)).neg
    · change Continuous (pderivE4 2 Φ)
      have hfn : pderivE4 2 Φ =
          fun q => -((coordCLM4 2 q - x_star 1) / regSpatial4 ε_reg x_star q) := by
        ext q; exact hpdi 1 q
      rw [hfn]
      exact (((coordCLM4 2).continuous.sub continuous_const).div hreg_cont
        fun q => ne_of_gt (regSpatial4_pos hε_pos x_star q)).neg
    · change Continuous (pderivE4 3 Φ)
      have hfn : pderivE4 3 Φ =
          fun q => -((coordCLM4 3 q - x_star 2) / regSpatial4 ε_reg x_star q) := by
        ext q; exact hpdi 2 q
      rw [hfn]
      exact (((coordCLM4 3).continuous.sub continuous_const).div hreg_cont
        fun q => ne_of_gt (regSpatial4_pos hε_pos x_star q)).neg
  have hxi_le1 : ∀ q : SpacetimePt4,
      ((spatialPart4 q 0 - x_star 0) / regSpatial4 ε_reg x_star q) ^ 2 +
      ((spatialPart4 q 1 - x_star 1) / regSpatial4 ε_reg x_star q) ^ 2 +
      ((spatialPart4 q 2 - x_star 2) / regSpatial4 ε_reg x_star q) ^ 2 ≤ 1 := by
    intro q
    have hR_pos := regSpatial4_pos hε_pos x_star q
    have hR_sq : (regSpatial4 ε_reg x_star q) ^ 2 = regSpatialSq4 ε_reg x_star q :=
      Real.sq_sqrt (le_of_lt (regSpatialSq4_pos hε_pos x_star q))
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_le_one (sq_pos_of_pos hR_pos), hR_sq]
    unfold regSpatialSq4
    have hc0 : spatialPart4 q 0 = q 1 := rfl
    have hc1 : spatialPart4 q 1 = q 2 := rfl
    have hc2 : spatialPart4 q 2 = q 3 := rfl
    rw [hc0, hc1, hc2]
    linarith [sq_pos_of_pos hε_pos]
  exact ⟨hcont, fun q => (hd_all q).differentiableAt, hpd0, hpdi, hd_cont, hxi_le1⟩

private lemma isCompact_conePhi_slab {r₀ T_star : ℝ} (hr₀ : 0 < r₀) (hT : 0 ≤ T_star)
    {x_star : Vec3}
    (hcone : ‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))) < (126 / 125 : ℝ) * r₀) :
    let slack := (126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))
    IsCompact {q : SpacetimePt4 | q 0 ∈ Icc 0 T_star ∧ 0 ≤ conePhi r₀ T_star slack x_star q} := by
  intro slack
  have hslack_pos : 0 < slack := sub_pos.mpr hcone
  have hΦ_cont := (hasFDerivAt_and_pderiv_conePhi hr₀ hT hslack_pos x_star).1
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨(isClosed_Icc.preimage (coordCLM4 0).continuous).inter
    (isClosed_le continuous_const hΦ_cont), ?_⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : SpacetimePt4)]
  refine ⟨T_star + (126 / 125 : ℝ) * r₀, fun q hq => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsp := (conePhi_nonneg_subset_DoD hr₀ hT hcone hq.1.1 hq.1.2 hq.2).2
  have hq_sq : ‖q‖ ^ 2 = (q 0) ^ 2 + ‖spatialPart4 q‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 =
      (q 0) ^ 2 + ((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2)
    ring
  have hsum_sq : ‖q‖ ^ 2 ≤ (T_star + (126 / 125 : ℝ) * r₀) ^ 2 := by
    rw [hq_sq]
    have h0_sq : (q 0) ^ 2 ≤ T_star ^ 2 :=
      pow_le_pow_left₀ hq.1.1 hq.1.2 2
    have hsp_sq : ‖spatialPart4 q‖ ^ 2 ≤ ((126 / 125 : ℝ) * r₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hsp) 2
    have hcross : 0 ≤ 2 * T_star * ((126 / 125 : ℝ) * r₀) := by positivity
    linarith [show (T_star + (126 / 125 : ℝ) * r₀) ^ 2 =
      T_star ^ 2 + ((126 / 125 : ℝ) * r₀) ^ 2 + 2 * T_star * ((126 / 125 : ℝ) * r₀) by ring]
  rw [← Real.sqrt_sq (norm_nonneg q), ← Real.sqrt_sq (by positivity : 0 ≤ T_star + (126 / 125 : ℝ) * r₀)]
  exact Real.sqrt_le_sqrt hsum_sq

private lemma continuousOn_sum_fin4 {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : Fin 4 → X → ℝ} (hf : ∀ α : Fin 4, ContinuousOn (f α) s) :
    ContinuousOn (fun r => ∑ α : Fin 4, f α r) s := by
  have hEq : (fun r => ∑ α : Fin 4, f α r) =
      fun r => ((f 0 r + f 1 r) + f 2 r) + f 3 r := by
    ext r; simp [Fin.sum_univ_four, add_assoc]
  rw [hEq]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma abs_mul_le_of_sq_le {x y Q : ℝ} (_hQ : 0 ≤ Q) (hx : x ^ 2 ≤ Q) (hy : y ^ 2 ≤ Q) :
    |x| * |y| ≤ Q := by
  have h0 : 0 ≤ x ^ 2 + y ^ 2 - 2 * (|x| * |y|) := by
    calc (0 : ℝ) ≤ (|x| - |y|) ^ 2 := sq_nonneg _
      _ = |x| ^ 2 + |y| ^ 2 - 2 * (|x| * |y|) := by ring
      _ = x ^ 2 + y ^ 2 - 2 * (|x| * |y|) := by rw [sq_abs, sq_abs]
  linarith

private lemma abs_waveEnergyRemainder4_le
    {B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ}
    {u : SpacetimePt4 → ℝ} {q : SpacetimePt4} {M : ℝ} (hM : 1 ≤ M)
    (hdB : ∀ α β γ : Fin 4, |pderivE4 α (fun r => B r β γ) q| ≤ M) :
    |waveEnergyRemainder4 B u q| ≤
      (35 * M) * ((u q) ^ 2 + ∑ α : Fin 4, (pderivE4 α u q) ^ 2) := by
  have hM0 : 0 ≤ M := by linarith
  let S : ℝ := (u q) ^ 2 + ∑ α : Fin 4, (pderivE4 α u q) ^ 2
  have hS0 : 0 ≤ S := add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdu_sq : ∀ α : Fin 4, (pderivE4 α u q) ^ 2 ≤ S := fun α =>
    (Finset.single_le_sum (fun γ _ => sq_nonneg (pderivE4 γ u q)) (Finset.mem_univ α)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  unfold waveEnergyRemainder4
  have h1 : |-pderivE4 0 (fun r => B r 0 0) q * (pderivE4 0 u q) ^ 2| ≤ M * S := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (pderivE4 0 u q))]
    exact mul_le_mul (hdB 0 0 0) (hdu_sq 0) (sq_nonneg _) hM0
  have h2 : |2 * (∑ i : Fin 3, pderivE4 i.succ (fun r => B r 0 i.succ) q) *
      (pderivE4 0 u q) ^ 2| ≤ 6 * M * S := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg (pderivE4 0 u q))]
    have hsum : |∑ i : Fin 3, pderivE4 i.succ (fun r => B r 0 i.succ) q| ≤ 3 * M := by
      calc |∑ i : Fin 3, pderivE4 i.succ (fun r => B r 0 i.succ) q|
          ≤ ∑ i : Fin 3, |pderivE4 i.succ (fun r => B r 0 i.succ) q| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, M := Finset.sum_le_sum fun i _ => hdB i.succ 0 i.succ
        _ = 3 * M := by simp
    calc 2 * |∑ i : Fin 3, pderivE4 i.succ (fun r => B r 0 i.succ) q| * (pderivE4 0 u q) ^ 2
        ≤ 2 * (3 * M) * S := by
          have := mul_le_mul hsum (hdu_sq 0) (sq_nonneg _) (by linarith)
          linarith
      _ = 6 * M * S := by ring
  have h3 : |∑ i : Fin 3, ∑ j : Fin 3,
      pderivE4 0 (fun r => B r i.succ j.succ) q *
        pderivE4 i.succ u q * pderivE4 j.succ u q| ≤ 9 * M * S := by
    have hinner : ∀ i : Fin 3, |∑ j : Fin 3,
        pderivE4 0 (fun r => B r i.succ j.succ) q *
          pderivE4 i.succ u q * pderivE4 j.succ u q| ≤ 3 * (M * S) := by
      intro i
      calc |∑ j : Fin 3, pderivE4 0 (fun r => B r i.succ j.succ) q *
              pderivE4 i.succ u q * pderivE4 j.succ u q|
          ≤ ∑ j : Fin 3, |pderivE4 0 (fun r => B r i.succ j.succ) q *
              pderivE4 i.succ u q * pderivE4 j.succ u q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (M * S) := Finset.sum_le_sum fun j _ => by
            rw [mul_assoc, abs_mul, abs_mul]
            exact mul_le_mul (hdB 0 i.succ j.succ)
              (abs_mul_le_of_sq_le hS0 (hdu_sq i.succ) (hdu_sq j.succ)) (by positivity) hM0
        _ = 3 * (M * S) := by simp
    calc |∑ i : Fin 3, ∑ j : Fin 3, pderivE4 0 (fun r => B r i.succ j.succ) q *
            pderivE4 i.succ u q * pderivE4 j.succ u q|
        ≤ ∑ i : Fin 3, |∑ j : Fin 3, pderivE4 0 (fun r => B r i.succ j.succ) q *
            pderivE4 i.succ u q * pderivE4 j.succ u q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, (3 * (M * S)) := Finset.sum_le_sum fun i _ => hinner i
      _ = 9 * M * S := by simp; ring
  have h4 : |2 * ∑ i : Fin 3, ∑ j : Fin 3,
      pderivE4 i.succ (fun r => B r i.succ j.succ) q *
        pderivE4 0 u q * pderivE4 j.succ u q| ≤ 18 * M * S := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hinner : ∀ i : Fin 3, |∑ j : Fin 3,
        pderivE4 i.succ (fun r => B r i.succ j.succ) q *
          pderivE4 0 u q * pderivE4 j.succ u q| ≤ 3 * (M * S) := by
      intro i
      calc |∑ j : Fin 3, pderivE4 i.succ (fun r => B r i.succ j.succ) q *
              pderivE4 0 u q * pderivE4 j.succ u q|
          ≤ ∑ j : Fin 3, |pderivE4 i.succ (fun r => B r i.succ j.succ) q *
              pderivE4 0 u q * pderivE4 j.succ u q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (M * S) := Finset.sum_le_sum fun j _ => by
            rw [mul_assoc, abs_mul, abs_mul]
            exact mul_le_mul (hdB i.succ i.succ j.succ)
              (abs_mul_le_of_sq_le hS0 (hdu_sq 0) (hdu_sq j.succ)) (by positivity) hM0
        _ = 3 * (M * S) := by simp
    have hsum : |∑ i : Fin 3, ∑ j : Fin 3, pderivE4 i.succ (fun r => B r i.succ j.succ) q *
        pderivE4 0 u q * pderivE4 j.succ u q| ≤ 9 * (M * S) := by
      calc |∑ i : Fin 3, ∑ j : Fin 3, pderivE4 i.succ (fun r => B r i.succ j.succ) q *
              pderivE4 0 u q * pderivE4 j.succ u q|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3, pderivE4 i.succ (fun r => B r i.succ j.succ) q *
              pderivE4 0 u q * pderivE4 j.succ u q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 3, (3 * (M * S)) := Finset.sum_le_sum fun i _ => hinner i
        _ = 9 * (M * S) := by simp; ring
    linarith
  have h5 : |2 * u q * pderivE4 0 u q| ≤ M * S := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h0 : 2 * (|u q| * |pderivE4 0 u q|) ≤ (u q) ^ 2 + (pderivE4 0 u q) ^ 2 := by
      have := sq_nonneg (|u q| - |pderivE4 0 u q|)
      have hsq : (|u q| - |pderivE4 0 u q|) ^ 2 =
          (u q) ^ 2 + (pderivE4 0 u q) ^ 2 - 2 * (|u q| * |pderivE4 0 u q|) := by
        calc (|u q| - |pderivE4 0 u q|) ^ 2 = |u q| ^ 2 + |pderivE4 0 u q| ^ 2 -
              2 * (|u q| * |pderivE4 0 u q|) := by ring
          _ = (u q) ^ 2 + (pderivE4 0 u q) ^ 2 - 2 * (|u q| * |pderivE4 0 u q|) := by
              rw [sq_abs, sq_abs]
      linarith
    have hleS : (u q) ^ 2 + (pderivE4 0 u q) ^ 2 ≤ S := by
      dsimp [S]
      linarith [Finset.single_le_sum (fun γ _ => sq_nonneg (pderivE4 γ u q))
        (Finset.mem_univ (0 : Fin 4))]
    have h1M : 1 * S ≤ M * S := mul_le_mul_of_nonneg_right hM hS0
    linarith
  have htri : ∀ (X1 X2 X3 X4 X5 : ℝ),
      |X1 - X2 + X3 - X4 + X5| ≤ |X1| + |X2| + |X3| + |X4| + |X5| := by
    intro X1 X2 X3 X4 X5
    linarith [abs_add_le (X1 - X2 + X3 - X4) X5,
      abs_sub (X1 - X2 + X3) X4,
      abs_add_le (X1 - X2) X3,
      abs_sub X1 X2]
  have hMS : 0 ≤ M * S := mul_nonneg hM0 hS0
  have hgoal := htri
    (-pderivE4 0 (fun r => B r 0 0) q * (pderivE4 0 u q) ^ 2)
    (2 * (∑ i : Fin 3, pderivE4 i.succ (fun r => B r 0 i.succ) q) * (pderivE4 0 u q) ^ 2)
    (∑ i : Fin 3, ∑ j : Fin 3, pderivE4 0 (fun r => B r i.succ j.succ) q *
      pderivE4 i.succ u q * pderivE4 j.succ u q)
    (2 * ∑ i : Fin 3, ∑ j : Fin 3, pderivE4 i.succ (fun r => B r i.succ j.succ) q *
      pderivE4 0 u q * pderivE4 j.succ u q)
    (2 * u q * pderivE4 0 u q)
  change _ ≤ (35 * M) * S
  linarith

private lemma contDiff_kasnerWaveMetric4 (c r₀ : ℝ) (k : ℕ∞) (α β : Fin 4) :
    ContDiff ℝ k (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r α β) := by
  by_cases hαβ : α = β
  · subst hαβ
    have hfn : (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r α α) =
        fun r => (c ^ 2 * kasnerWaveSign α) *
          Real.exp ((kasnerWaveExpCoeff α / r₀) * coordCLM4 0 r) := by
      ext r; simp [kasnerWaveMetric4, div_eq_mul_inv, mul_assoc, mul_comm]
    rw [hfn]
    exact contDiff_const.mul ((contDiff_const.mul (coordCLM4 0).contDiff).exp)
  · have hfn : (fun r : SpacetimePt4 => kasnerWaveMetric4 c r₀ r α β) = fun _ => 0 := by
      ext r; simp [kasnerWaveMetric4, Matrix.diagonal_apply_ne _ hαβ]
    rw [hfn]; exact contDiff_const

private lemma hasDerivAt_sum_fin4 {f : Fin 4 → ℝ → ℝ} {f' : Fin 4 → ℝ} {τ : ℝ}
    (hf : ∀ α : Fin 4, HasDerivAt (f α) (f' α) τ) :
    HasDerivAt (fun s => ∑ α : Fin 4, f α s) (∑ α : Fin 4, f' α) τ := by
  have hfn : (fun s => ∑ α : Fin 4, f α s) =
      fun s => ((f 0 s + f 1 s) + f 2 s) + f 3 s := by
    ext s; simp [Fin.sum_univ_four, add_assoc]
  have hval : (∑ α : Fin 4, f' α) = ((f' 0 + f' 1) + f' 2) + f' 3 := by
    simp [Fin.sum_univ_four, add_assoc]
  rw [hfn, hval]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma waveEnergyDensity4_const_eq
    (B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ) (u : SpacetimePt4 → ℝ) (q : SpacetimePt4) :
    waveEnergyDensity4 (fun _ => B q) u q = waveEnergyDensity4 B u q := rfl

private lemma waveSpatialFlux4_const_eq
    (B : SpacetimePt4 → Matrix (Fin 4) (Fin 4) ℝ) (u : SpacetimePt4 → ℝ)
    (i : Fin 3) (q : SpacetimePt4) :
    waveSpatialFlux4 (fun _ => B q) u i q = waveSpatialFlux4 B u i q := rfl

private lemma wave_cone_pointwise_gronwall_bound
    {G : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    {c r₀ T_star slack M m₀ ε_B : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hT_nn : 0 ≤ T_star) (hslack_pos : 0 < slack)
    (hM_ge1 : 1 ≤ M) (hm₀_pos : 0 < m₀)
    {x_star : Vec3}
    (hG_vac : SatisfiesEinsteinVacuum4 G U)
    (hG_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U)
    (hG_harm : ∀ r ∈ U, ∀ ρ : Fin 4, harmonicGaugeVec4 G r ρ = 0)
    (hcoerc_cone : ∀ (q : SpacetimePt4) (B : Matrix (Fin 4) (Fin 4) ℝ)
      (u : SpacetimePt4 → ℝ) (ξ : Fin 3 → ℝ),
      0 ≤ q 0 → q 0 ≤ T_star →
      (∀ α β : Fin 4, |B α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β| ≤ ε_B) →
      (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 ≤ 1 →
      (m₀ / 2) * ((u q) ^ 2 + ∑ α : Fin 4, (pderivE4 α u q) ^ 2) ≤
        waveEnergyDensity4 (fun _ => B) u q ∧
      0 ≤ (Real.exp (-(q 0 / r₀)) + slack / (4 * (T_star + 1))) *
            waveEnergyDensity4 (fun _ => B) u q +
          ∑ i : Fin 3, ξ i * waveSpatialFlux4 (fun _ => B) u i q)
    {q : SpacetimePt4} (hq0 : 0 ≤ q 0) (hqT : q 0 ≤ T_star)
    (h_in_good : 0 < conePhi r₀ T_star slack x_star q →
      q ∈ U ∧
      (∀ α β : Fin 4, |(G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β| ≤ ε_B) ∧
      (∀ α β : Fin 4, |G q α β| ≤ M ∧ |(G q)⁻¹ α β| ≤ M ∧
        |kasnerWaveMetric4 c r₀ q α β| ≤ M ∧ |(kasnerWaveMetric4 c r₀ q)⁻¹ α β| ≤ M) ∧
      (∀ κ α β : Fin 4, |pderivE4 κ (fun s => G s α β) q| ≤ M ∧
        |pderivE4 κ (fun s => (G s)⁻¹ α β) q| ≤ M ∧
        |pderivE4 κ (fun s => kasnerWaveMetric4 c r₀ s α β) q| ≤ M) ∧
      (∀ κ η' α β : Fin 4, |pderivE4 κ (pderivE4 η' (fun s => kasnerWaveMetric4 c r₀ s α β)) q| ≤ M)) :
    let Φ := conePhi r₀ T_star slack x_star
    let u : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun μ ν r => G r μ ν - kasnerWaveMetric4 c r₀ r μ ν
    let e_fn : Fin 4 → Fin 4 → SpacetimePt4 → ℝ :=
      fun μ ν => waveEnergyDensity4 (fun r => (G r)⁻¹) (u μ ν)
    let P_fn : Fin 4 → Fin 4 → Fin 3 → SpacetimePt4 → ℝ :=
      fun μ ν i => waveSpatialFlux4 (fun r => (G r)⁻¹) (u μ ν) i
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      ((coneCutoff (Φ q) * pderivE4 0 (e_fn μ ν) q +
          (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q) +
        ∑ i : Fin 3,
          (coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
            (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q))) ≤
    ((600000000 * M ^ 7) * (2 / m₀)) *
      ∑ μ : Fin 4, ∑ ν : Fin 4, coneCutoff (Φ q) * e_fn μ ν q := by
  intro Φ u e_fn P_fn
  obtain ⟨_, _, hpd0_Φ, hpdi_Φ, _, hxi_Φ⟩ :=
    hasFDerivAt_and_pderiv_conePhi hr₀ hT_nn hslack_pos x_star
  by_cases hΦq : 0 < Φ q
  · obtain ⟨hqU, hεB_q, hM1, hM2, hM3⟩ := h_in_good hΦq
    have hG_cd1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun r => G r α β) U :=
      fun α β => (hG_cd2 α β).of_le (by norm_num)
    have hG_det_ne : ∀ r ∈ U, (G r).det ≠ 0 :=
      fun r hr => ne_of_lt (hG_vac.lorentzian.det_neg r hr)
    have hG₀_lor := isLorentzianMetric4_kasnerWaveMetric4 (r₀ := r₀) hc
    have hG₀_det_ne : ∀ r : SpacetimePt4, (kasnerWaveMetric4 c r₀ r).det ≠ 0 :=
      fun r => ne_of_lt (hG₀_lor.det_neg r trivial)
    have hG₀_cd : ∀ (k : ℕ∞) (α β : Fin 4),
        ContDiff ℝ k (fun s => kasnerWaveMetric4 c r₀ s α β) :=
      fun k α β => contDiff_kasnerWaveMetric4 c r₀ k α β
    have hB_diff_q : ∀ α β : Fin 4, DifferentiableAt ℝ (fun r => (G r)⁻¹ α β) q := fun α β =>
      ((contDiffAt_inv_sym2Field4 (fun μ ν => (hG_cd2 μ ν).contDiffAt (hU.mem_nhds hqU))
        (hG_det_ne q hqU) α β).of_le (by norm_num)).differentiableAt one_ne_zero
    have hu_cd2_q : ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (u μ ν) q := fun μ ν =>
      ((hG_cd2 μ ν).contDiffAt (hU.mem_nhds hqU)).sub (hG₀_cd 2 μ ν).contDiffAt
    have hcone_term_nonpos : ∀ μ ν : Fin 4,
        (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q +
          ∑ i : Fin 3, (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q ≤ 0 := by
      intro μ ν
      have hco2 := (hcoerc_cone q (G q)⁻¹ (u μ ν)
        (fun i => (spatialPart4 q i - x_star i) / regSpatial4 (slack / 16) x_star q)
        hq0 hqT hεB_q (hxi_Φ q)).2
      simp_rw [waveEnergyDensity4_const_eq (fun r => (G r)⁻¹),
               waveSpatialFlux4_const_eq (fun r => (G r)⁻¹)] at hco2
      have hdW_eq :
          (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q +
            ∑ i : Fin 3, (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q =
          -(coneCutoffDeriv (Φ q) *
            ((Real.exp (-(q 0 / r₀)) + slack / (4 * (T_star + 1))) * e_fn μ ν q +
              ∑ i : Fin 3, ((spatialPart4 q i - x_star i) /
                regSpatial4 (slack / 16) x_star q) * P_fn μ ν i q)) := by
        rw [hpd0_Φ q]
        have hs : (∑ i : Fin 3, (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q) =
            -(coneCutoffDeriv (Φ q) * ∑ i : Fin 3,
              ((spatialPart4 q i - x_star i) / regSpatial4 (slack / 16) x_star q) *
                P_fn μ ν i q) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hpdi_Φ i q]; ring
        rw [hs]; ring
      rw [hdW_eq]
      exact neg_nonpos.mpr (mul_nonneg (coneCutoffDeriv_nonneg _) hco2)
    have hharm_G_deriv : ∀ κ ρ : Fin 4,
        pderivE4 κ (fun r => harmonicGaugeVec4 G r ρ) q = 0 := by
      intro κ ρ
      have hev : (fun r => harmonicGaugeVec4 G r ρ) =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hqU] with r hr
        exact hG_harm r hr ρ
      rw [pderivE4_eq_of_eventuallyEq hev κ, pderivE4_const]
    have hharm_G₀_deriv : ∀ κ ρ : Fin 4,
        pderivE4 κ (fun r => harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) r ρ) q = 0 := by
      intro κ ρ
      have hfn : (fun r => harmonicGaugeVec4 (kasnerWaveMetric4 c r₀) r ρ) = fun _ => 0 := by
        ext r; exact harmonicGaugeVec4_kasnerWaveMetric4 hc hr₀ r ρ
      rw [hfn, pderivE4_const]
    let D_G : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun α => Matrix.of fun β γ => pderivE4 α (fun r => G r β γ) q
    let D_G₀ : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
      fun α => Matrix.of fun β γ => pderivE4 α (fun r => kasnerWaveMetric4 c r₀ r β γ) q
    have hpde_G : ∀ μ ν : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (fun r => G r μ ν)) q =
          harmonicLowerOrder4 (G q) (G q)⁻¹ D_G μ ν := by
      intro μ ν
      have hid := two_mul_ricci4_sub_harmonic_deriv_eq hU hG_vac.lorentzian.symm
        hG_det_ne hG_cd2 hqU μ ν
      simp only [hG_vac.ricci_eq_zero q hqU μ ν, hharm_G_deriv, mul_zero,
        Finset.sum_const_zero, sub_zero] at hid
      linarith
    have hpde_G₀ : ∀ μ ν : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4,
          (kasnerWaveMetric4 c r₀ q)⁻¹ α β *
            pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q =
          harmonicLowerOrder4 (kasnerWaveMetric4 c r₀ q) (kasnerWaveMetric4 c r₀ q)⁻¹ D_G₀ μ ν := by
      intro μ ν
      have hid := two_mul_ricci4_sub_harmonic_deriv_eq isOpen_univ hG₀_lor.symm
        (fun r _ => hG₀_det_ne r) (fun α β => (hG₀_cd 2 α β).contDiffOn) (Set.mem_univ q) μ ν
      simp only [(satisfiesEinsteinVacuum4_kasnerWaveMetric4 hc hr₀).ricci_eq_zero q trivial μ ν,
        hharm_G₀_deriv, mul_zero, Finset.sum_const_zero, sub_zero] at hid
      linarith
    have hBA : (G q)⁻¹ * G q = 1 := matrix_inv_mul_of_det_ne_zero (hG_det_ne q hqU)
    have hA₀B₀ : kasnerWaveMetric4 c r₀ q * (kasnerWaveMetric4 c r₀ q)⁻¹ = 1 :=
      matrix_mul_inv_of_det_ne_zero (hG₀_det_ne q)
    have hLip := abs_harmonicLowerOrder4_sub_le hM_ge1 hBA hA₀B₀
      (fun α β => (hM1 α β).1) (fun α β => (hM1 α β).2.2.1)
      (fun α β => (hM1 α β).2.1) (fun α β => (hM1 α β).2.2.2)
      (fun κ α β => (hM2 κ α β).1) (fun κ α β => (hM2 κ α β).2.2)
    let Δ : ℝ := (∑ γ : Fin 4, ∑ δ : Fin 4, |G q γ δ - kasnerWaveMetric4 c r₀ q γ δ|) +
      (∑ κ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, |D_G κ γ δ - D_G₀ κ γ δ|)
    have hΔ_eq : Δ = (∑ γ : Fin 4, ∑ δ : Fin 4, |u γ δ q|) +
        (∑ κ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, |pderivE4 κ (u γ δ) q|) := by
      dsimp only [Δ, u, D_G, D_G₀]
      congr 1
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun γ _ =>
        Finset.sum_congr rfl fun δ _ => ?_
      have hd1 : DifferentiableAt ℝ (fun r => G r γ δ) q :=
        ((hG_cd1 γ δ).contDiffAt (hU.mem_nhds hqU)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun r => kasnerWaveMetric4 c r₀ r γ δ) q :=
        (hG₀_cd 1 γ δ).contDiffAt.differentiableAt one_ne_zero
      rw [Matrix.of_apply, Matrix.of_apply, ← pderivE4_sub hd1 hd2 κ]
    let Q_jet : ℝ := ∑ γ : Fin 4, ∑ δ : Fin 4,
      ((u γ δ q) ^ 2 + ∑ κ : Fin 4, (pderivE4 κ (u γ δ) q) ^ 2)
    have hQ_nn : 0 ≤ Q_jet := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hterm_Q_le : ∀ γ δ : Fin 4,
        (u γ δ q) ^ 2 + ∑ k : Fin 4, (pderivE4 k (u γ δ) q) ^ 2 ≤ Q_jet := by
      intro γ δ
      have h2 : (u γ δ q) ^ 2 + ∑ k : Fin 4, (pderivE4 k (u γ δ) q) ^ 2 ≤
          ∑ d : Fin 4, ((u γ d q) ^ 2 + ∑ k : Fin 4, (pderivE4 k (u γ d) q) ^ 2) :=
        Finset.single_le_sum
          (fun d _ => add_nonneg (sq_nonneg (u γ d q))
            (Finset.sum_nonneg fun k _ => sq_nonneg (pderivE4 k (u γ d) q)))
          (Finset.mem_univ δ)
      have h3 : (∑ d : Fin 4, ((u γ d q) ^ 2 + ∑ k : Fin 4, (pderivE4 k (u γ d) q) ^ 2)) ≤ Q_jet :=
        Finset.single_le_sum
          (fun g _ => Finset.sum_nonneg fun d _ => add_nonneg (sq_nonneg (u g d q))
            (Finset.sum_nonneg fun k _ => sq_nonneg (pderivE4 k (u g d) q)))
          (Finset.mem_univ γ)
      exact h2.trans h3
    have hu_le_Q : ∀ γ δ : Fin 4, (u γ δ q) ^ 2 ≤ Q_jet := fun γ δ =>
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hterm_Q_le γ δ)
    have hdu_le_Q : ∀ κ γ δ : Fin 4, (pderivE4 κ (u γ δ) q) ^ 2 ≤ Q_jet := fun κ γ δ =>
      ((Finset.single_le_sum (fun k _ => sq_nonneg (pderivE4 k (u γ δ) q))
        (Finset.mem_univ κ)).trans (le_add_of_nonneg_left (sq_nonneg _))).trans (hterm_Q_le γ δ)
    have hdu0_mul_Δ : ∀ μ ν : Fin 4, |pderivE4 0 (u μ ν) q| * Δ ≤ 80 * Q_jet := by
      intro μ ν
      rw [hΔ_eq, mul_add]
      have hp1 : |pderivE4 0 (u μ ν) q| * (∑ γ : Fin 4, ∑ δ : Fin 4, |u γ δ q|) ≤
          16 * Q_jet := by
        rw [Finset.mul_sum]
        calc ∑ γ : Fin 4, |pderivE4 0 (u μ ν) q| * ∑ δ : Fin 4, |u γ δ q|
            = ∑ γ : Fin 4, ∑ δ : Fin 4, |pderivE4 0 (u μ ν) q| * |u γ δ q| :=
              Finset.sum_congr rfl fun γ _ => Finset.mul_sum _ _ _
          _ ≤ ∑ _γ : Fin 4, ∑ _δ : Fin 4, Q_jet :=
              Finset.sum_le_sum fun γ _ => Finset.sum_le_sum fun δ _ =>
                abs_mul_le_of_sq_le hQ_nn (hdu_le_Q 0 μ ν) (hu_le_Q γ δ)
          _ = 16 * Q_jet := by simp; ring
      have hp2 : |pderivE4 0 (u μ ν) q| *
          (∑ κ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4, |pderivE4 κ (u γ δ) q|) ≤ 64 * Q_jet := by
        rw [Finset.mul_sum]
        calc ∑ κ : Fin 4, |pderivE4 0 (u μ ν) q| * ∑ γ : Fin 4, ∑ δ : Fin 4, |pderivE4 κ (u γ δ) q|
            = ∑ κ : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
                |pderivE4 0 (u μ ν) q| * |pderivE4 κ (u γ δ) q| :=
              Finset.sum_congr rfl fun κ _ => by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun γ _ => Finset.mul_sum _ _ _
          _ ≤ ∑ _κ : Fin 4, ∑ _γ : Fin 4, ∑ _δ : Fin 4, Q_jet :=
              Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun γ _ =>
                Finset.sum_le_sum fun δ _ =>
                  abs_mul_le_of_sq_le hQ_nn (hdu_le_Q 0 μ ν) (hdu_le_Q κ γ δ)
          _ = 64 * Q_jet := by simp; ring
      linarith
    have hbox_u_bd : ∀ μ ν : Fin 4,
        |∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (u μ ν)) q| ≤
          (200016 * M ^ 7) * Δ := by
      intro μ ν
      have hdd_sub : ∀ α β : Fin 4,
          pderivE4 α (pderivE4 β (u μ ν)) q =
            pderivE4 α (pderivE4 β (fun r => G r μ ν)) q -
              pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q := by
        intro α β
        have hev1 : pderivE4 β (u μ ν) =ᶠ[𝓝 q]
            fun r => pderivE4 β (fun s => G s μ ν) r -
              pderivE4 β (fun s => kasnerWaveMetric4 c r₀ s μ ν) r := by
          filter_upwards [hU.mem_nhds hqU] with r hr
          exact pderivE4_sub
            (((hG_cd1 μ ν).contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero)
            ((hG₀_cd 1 μ ν).contDiffAt.differentiableAt one_ne_zero) β
        rw [pderivE4_eq_of_eventuallyEq hev1 α]
        have hdG_b : DifferentiableAt ℝ (pderivE4 β (fun s => G s μ ν)) q :=
          ((ContinuousLinearMap.apply ℝ ℝ (basisE4 β)).differentiableAt).comp q
            ((((hG_cd2 μ ν).contDiffAt (hU.mem_nhds hqU)).fderiv_right
              (by norm_num)).differentiableAt one_ne_zero)
        have hdG₀_b : DifferentiableAt ℝ
            (pderivE4 β (fun s => kasnerWaveMetric4 c r₀ s μ ν)) q :=
          ((ContinuousLinearMap.apply ℝ ℝ (basisE4 β)).differentiableAt).comp q
            (((hG₀_cd 2 μ ν).contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
        exact pderivE4_sub hdG_b hdG₀_b α
      have hdecomp : (∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (u μ ν)) q) =
          (harmonicLowerOrder4 (G q) (G q)⁻¹ D_G μ ν -
            harmonicLowerOrder4 (kasnerWaveMetric4 c r₀ q) (kasnerWaveMetric4 c r₀ q)⁻¹ D_G₀ μ ν) -
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β) *
              pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q := by
        simp_rw [hdd_sub]
        have h1 : (∑ α : Fin 4, ∑ β : Fin 4,
            (G q)⁻¹ α β * (pderivE4 α (pderivE4 β (fun r => G r μ ν)) q -
              pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q)) =
            (∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (fun r => G r μ ν)) q) -
            (∑ α : Fin 4, ∑ β : Fin 4,
              (kasnerWaveMetric4 c r₀ q)⁻¹ α β *
                pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q) -
            ∑ α : Fin 4, ∑ β : Fin 4,
              ((G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β) *
                pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q := by
          simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h1, hpde_G μ ν, hpde_G₀ μ ν]
      rw [hdecomp]
      have hΔ_nn : 0 ≤ Δ := by
        rw [hΔ_eq]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hquasi : |∑ α : Fin 4, ∑ β : Fin 4,
          ((G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β) *
            pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q| ≤
          (16 * M ^ 7) * Δ := by
        have h16 : |∑ α : Fin 4, ∑ β : Fin 4,
            ((G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β) *
              pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q| ≤
            16 * (M ^ 3 * Δ) := by
          refine abs_sum_fin4_sq_le fun α β => ?_
          rw [abs_mul]
          calc |(G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β| *
                |pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q|
              ≤ (M ^ 2 * Δ) * M := mul_le_mul (hLip.1 α β) (hM3 α β μ ν)
                  (abs_nonneg _) (by positivity)
            _ = M ^ 3 * Δ := by ring
        have hm37 : M ^ 3 ≤ M ^ 7 := pow_le_pow_right₀ hM_ge1 (by norm_num)
        have hm_mul := mul_le_mul_of_nonneg_right hm37 hΔ_nn
        linarith
      have hlow_bd : |harmonicLowerOrder4 (G q) (G q)⁻¹ D_G μ ν -
          harmonicLowerOrder4 (kasnerWaveMetric4 c r₀ q)
            (kasnerWaveMetric4 c r₀ q)⁻¹ D_G₀ μ ν| ≤ (200000 * M ^ 7) * Δ := hLip.2 μ ν
      linarith [abs_sub (harmonicLowerOrder4 (G q) (G q)⁻¹ D_G μ ν -
          harmonicLowerOrder4 (kasnerWaveMetric4 c r₀ q) (kasnerWaveMetric4 c r₀ q)⁻¹ D_G₀ μ ν)
        (∑ α : Fin 4, ∑ β : Fin 4,
          ((G q)⁻¹ α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β) *
            pderivE4 α (pderivE4 β (fun r => kasnerWaveMetric4 c r₀ r μ ν)) q)]
    have hdiv_μν : ∀ μ ν : Fin 4,
        pderivE4 0 (e_fn μ ν) q + ∑ i : Fin 3, pderivE4 i.succ (P_fn μ ν i) q ≤
          (33000000 * M ^ 7) * Q_jet := by
      intro μ ν
      have hdiv_id := pderivE4_waveEnergy_add_spatial_flux
        (hG_vac.lorentzian.symm q hqU).inv hB_diff_q (hu_cd2_q μ ν)
      change pderivE4 0 (e_fn μ ν) q + ∑ i : Fin 3, pderivE4 i.succ (P_fn μ ν i) q = _ at hdiv_id
      rw [hdiv_id]
      have hrem := abs_waveEnergyRemainder4_le (B := fun r => (G r)⁻¹) (u := u μ ν) hM_ge1
        (fun α β γ => (hM2 α β γ).2.1)
      have hjet_le_Q : (u μ ν q) ^ 2 + ∑ α : Fin 4, (pderivE4 α (u μ ν) q) ^ 2 ≤ Q_jet :=
        hterm_Q_le μ ν
      have hm17 : M ≤ M ^ 7 := by
        simpa using pow_le_pow_right₀ hM_ge1 (by norm_num : 1 ≤ 7)
      have hrem_Q : waveEnergyRemainder4 (fun r => (G r)⁻¹) (u μ ν) q ≤ (35 * M ^ 7) * Q_jet := by
        have h1 := (le_abs_self _).trans hrem
        have h2 : (35 * M) * ((u μ ν q) ^ 2 + ∑ α : Fin 4, (pderivE4 α (u μ ν) q) ^ 2) ≤
            (35 * M ^ 7) * Q_jet :=
          mul_le_mul (by linarith) hjet_le_Q
            (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (by positivity)
        exact h1.trans h2
      have hpde_Q : -2 * pderivE4 0 (u μ ν) q *
          (∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (u μ ν)) q) ≤
          (32002560 * M ^ 7) * Q_jet := by
        have h1 := le_abs_self (-2 * pderivE4 0 (u μ ν) q *
          (∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (u μ ν)) q))
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
        have h2 : 2 * |pderivE4 0 (u μ ν) q| *
            |∑ α : Fin 4, ∑ β : Fin 4, (G q)⁻¹ α β * pderivE4 α (pderivE4 β (u μ ν)) q| ≤
            2 * |pderivE4 0 (u μ ν) q| * ((200016 * M ^ 7) * Δ) :=
          mul_le_mul_of_nonneg_left (hbox_u_bd μ ν) (by positivity)
        have h3 : 2 * |pderivE4 0 (u μ ν) q| * ((200016 * M ^ 7) * Δ) =
            (400032 * M ^ 7) * (|pderivE4 0 (u μ ν) q| * Δ) := by ring
        have h4 : (400032 * M ^ 7) * (|pderivE4 0 (u μ ν) q| * Δ) ≤
            (400032 * M ^ 7) * (80 * Q_jet) :=
          mul_le_mul_of_nonneg_left (hdu0_mul_Δ μ ν) (by positivity)
        linarith
      have hM7Q : 0 ≤ M ^ 7 * Q_jet := mul_nonneg (by positivity) hQ_nn
      linarith
    have hQ_coerc : Q_jet ≤ (2 / m₀) * ∑ μ : Fin 4, ∑ ν : Fin 4, e_fn μ ν q := by
      have hsum_co : (m₀ / 2) * Q_jet ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, e_fn μ ν q := by
        dsimp [Q_jet]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ν _ => ?_
        have hco1 := (hcoerc_cone q (G q)⁻¹ (u μ ν)
          (fun i => (spatialPart4 q i - x_star i) / regSpatial4 (slack / 16) x_star q)
          hq0 hqT hεB_q (hxi_Φ q)).1
        rwa [waveEnergyDensity4_const_eq (fun r => (G r)⁻¹)] at hco1
      have hpos_2m : 0 < 2 / m₀ := div_pos zero_lt_two hm₀_pos
      have hmul := mul_le_mul_of_nonneg_left hsum_co (le_of_lt hpos_2m)
      have hcancel : (2 / m₀) * ((m₀ / 2) * Q_jet) = Q_jet := by
        field_simp [ne_of_gt hm₀_pos]
      rwa [hcancel] at hmul
    have hWq_nn : 0 ≤ coneCutoff (Φ q) := coneCutoff_nonneg _
    have hsum16 : (∑ μ : Fin 4, ∑ ν : Fin 4,
        ((coneCutoff (Φ q) * pderivE4 0 (e_fn μ ν) q +
            (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q) +
          ∑ i : Fin 3,
            (coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
              (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q))) ≤
        ∑ μ : Fin 4, ∑ ν : Fin 4, coneCutoff (Φ q) * ((33000000 * M ^ 7) * Q_jet) := by
      refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
      have hrew : (coneCutoff (Φ q) * pderivE4 0 (e_fn μ ν) q +
          (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q) +
          (∑ i : Fin 3, (coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
            (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q)) =
          coneCutoff (Φ q) * (pderivE4 0 (e_fn μ ν) q + ∑ i : Fin 3, pderivE4 i.succ (P_fn μ ν i) q) +
          ((coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q +
            ∑ i : Fin 3, (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left (hdiv_μν μ ν) hWq_nn
      have h2 := hcone_term_nonpos μ ν
      linarith
    have hconst16 : (∑ _μ : Fin 4, ∑ _ν : Fin 4,
        coneCutoff (Φ q) * ((33000000 * M ^ 7) * Q_jet)) =
        coneCutoff (Φ q) * ((528000000 * M ^ 7) * Q_jet) := by simp; ring
    have hstep_Q : coneCutoff (Φ q) * ((528000000 * M ^ 7) * Q_jet) ≤
        coneCutoff (Φ q) * ((600000000 * M ^ 7) * Q_jet) := by
      have hM7Q : 0 ≤ M ^ 7 * Q_jet := mul_nonneg (by positivity) hQ_nn
      exact mul_le_mul_of_nonneg_left (by linarith) hWq_nn
    have hstep_E : coneCutoff (Φ q) * ((600000000 * M ^ 7) * Q_jet) ≤
        ((600000000 * M ^ 7) * (2 / m₀)) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, coneCutoff (Φ q) * e_fn μ ν q := by
      have h1 : (600000000 * M ^ 7) * Q_jet ≤
          (600000000 * M ^ 7) * ((2 / m₀) * ∑ μ : Fin 4, ∑ ν : Fin 4, e_fn μ ν q) :=
        mul_le_mul_of_nonneg_left hQ_coerc (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hWq_nn
      have hpull : coneCutoff (Φ q) * ∑ μ : Fin 4, ∑ ν : Fin 4, e_fn μ ν q =
          ∑ μ : Fin 4, ∑ ν : Fin 4, coneCutoff (Φ q) * e_fn μ ν q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => Finset.mul_sum _ _ _
      have hrew : coneCutoff (Φ q) * ((600000000 * M ^ 7) * ((2 / m₀) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, e_fn μ ν q)) =
          ((600000000 * M ^ 7) * (2 / m₀)) *
            ∑ μ : Fin 4, ∑ ν : Fin 4, coneCutoff (Φ q) * e_fn μ ν q := by
        rw [← hpull]; ring
      rwa [hrew] at h2
    exact (hsum16.trans_eq hconst16).trans (hstep_Q.trans hstep_E)
  · have hΦ_le : Φ q ≤ 0 := not_lt.mp hΦq
    have hW0 : coneCutoff (Φ q) = 0 := coneCutoff_eq_zero_of_le_zero hΦ_le
    have hdW0 : coneCutoffDeriv (Φ q) = 0 := by
      simp [coneCutoffDeriv, not_lt.mpr hΦ_le]
    simp [hW0, hdW0]

private lemma continuous_slice_of_Icc3 {a b : ℝ} {F : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hF : Continuous (fun p : ↥(Icc a b) × ℝ × ℝ × ℝ => F p.1.1 p.2.1 p.2.2.1 p.2.2.2))
    {τ : ℝ} (hτ : τ ∈ Icc a b) :
    Continuous (fun p : ℝ × ℝ × ℝ => F τ p.1 p.2.1 p.2.2) :=
  hF.comp (Continuous.prodMk (Continuous.subtype_mk continuous_const fun _ => hτ) continuous_id)

private lemma wave_cone_gronwall_step
    {G : Sym2Field4} {U V_good : Set SpacetimePt4}
    (hU : IsOpen U) (hV_good_open : IsOpen V_good) (hV_sub_U : V_good ⊆ U)
    {c r₀ T_star τ₁ M m₀ ε_B : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hT_nn : 0 ≤ T_star)
    (hτ₁_pos : 0 < τ₁) (hτ₁_le_T : τ₁ ≤ T_star)
    (hM_ge1 : 1 ≤ M) (hm₀_pos : 0 < m₀)
    {x_star : Vec3}
    (hcone : ‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))) < (126 / 125 : ℝ) * r₀)
    (hG_vac : SatisfiesEinsteinVacuum4 G U)
    (hG_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U)
    (hG_harm : ∀ r ∈ U, ∀ ρ : Fin 4, harmonicGaugeVec4 G r ρ = 0)
    (hΩ_sub : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀), mkSpacetimePt4 0 x ∈ U)
    (hjet0 : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀),
      G (mkSpacetimePt4 0 x) = kasnerWaveMetric4 c r₀ (mkSpacetimePt4 0 x) ∧
      ∀ α μ ν : Fin 4,
        pderivE4 α (fun r => G r μ ν) (mkSpacetimePt4 0 x) =
          pderivE4 α (fun r => kasnerWaveMetric4 c r₀ r μ ν) (mkSpacetimePt4 0 x))
    (hcov_τ₁ : ∀ q : SpacetimePt4, q 0 ∈ Icc 0 τ₁ →
      0 ≤ conePhi r₀ T_star
        ((126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))) x_star q →
      q ∈ V_good)
    (hV_εB : ∀ r ∈ V_good, ∀ α β : Fin 4,
      |(G r)⁻¹ α β - (kasnerWaveMetric4 c r₀ r)⁻¹ α β| ≤ ε_B)
    (hV_M : ∀ r ∈ V_good,
      (∀ α β : Fin 4, |G r α β| ≤ M ∧ |(G r)⁻¹ α β| ≤ M ∧
        |kasnerWaveMetric4 c r₀ r α β| ≤ M ∧ |(kasnerWaveMetric4 c r₀ r)⁻¹ α β| ≤ M) ∧
      (∀ κ α β : Fin 4, |pderivE4 κ (fun s => G s α β) r| ≤ M ∧
        |pderivE4 κ (fun s => (G s)⁻¹ α β) r| ≤ M ∧
        |pderivE4 κ (fun s => kasnerWaveMetric4 c r₀ s α β) r| ≤ M) ∧
      (∀ κ η' α β : Fin 4,
        |pderivE4 κ (pderivE4 η' (fun s => kasnerWaveMetric4 c r₀ s α β)) r| ≤ M))
    (hcoerc_cone : ∀ (q : SpacetimePt4) (B : Matrix (Fin 4) (Fin 4) ℝ)
      (u : SpacetimePt4 → ℝ) (ξ : Fin 3 → ℝ),
      0 ≤ q 0 → q 0 ≤ T_star →
      (∀ α β : Fin 4, |B α β - (kasnerWaveMetric4 c r₀ q)⁻¹ α β| ≤ ε_B) →
      (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 ≤ 1 →
      (m₀ / 2) * ((u q) ^ 2 + ∑ α : Fin 4, (pderivE4 α u q) ^ 2) ≤
        waveEnergyDensity4 (fun _ => B) u q ∧
      0 ≤ (Real.exp (-(q 0 / r₀)) +
            ((126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))) /
              (4 * (T_star + 1))) * waveEnergyDensity4 (fun _ => B) u q +
          ∑ i : Fin 3, ξ i * waveSpatialFlux4 (fun _ => B) u i q) :
    ∀ q : SpacetimePt4, q 0 ∈ Icc 0 τ₁ →
      0 ≤ conePhi r₀ T_star
        ((126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))) x_star q →
      G q = kasnerWaveMetric4 c r₀ q := by
  let slack : ℝ := (126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))
  have hslack_pos : 0 < slack := sub_pos.mpr hcone
  let Φ : SpacetimePt4 → ℝ := conePhi r₀ T_star slack x_star
  obtain ⟨hΦ_cont, hΦ_diff, _, _, hdΦ_cont, hxi_Φ⟩ :=
    hasFDerivAt_and_pderiv_conePhi hr₀ hT_nn hslack_pos x_star
  have hG_cd1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun r => G r α β) U :=
    fun α β => (hG_cd2 α β).of_le (by norm_num)
  have hG_det_ne : ∀ r ∈ U, (G r).det ≠ 0 :=
    fun r hr => ne_of_lt (hG_vac.lorentzian.det_neg r hr)
  have hG₀_cd : ∀ (k : ℕ∞) (α β : Fin 4),
      ContDiff ℝ k (fun s => kasnerWaveMetric4 c r₀ s α β) :=
    fun k α β => contDiff_kasnerWaveMetric4 c r₀ k α β
  have hB_cd1_at : ∀ r ∈ U, ∀ α β : Fin 4, ContDiffAt ℝ 1 (fun s => (G s)⁻¹ α β) r :=
    fun r hr α β => (contDiffAt_inv_sym2Field4
      (fun μ ν => (hG_cd2 μ ν).contDiffAt (hU.mem_nhds hr)) (hG_det_ne r hr) α β).of_le (by norm_num)
  let u : Fin 4 → Fin 4 → SpacetimePt4 → ℝ := fun μ ν r => G r μ ν - kasnerWaveMetric4 c r₀ r μ ν
  let e_fn : Fin 4 → Fin 4 → SpacetimePt4 → ℝ :=
    fun μ ν => waveEnergyDensity4 (fun r => (G r)⁻¹) (u μ ν)
  let P_fn : Fin 4 → Fin 4 → Fin 3 → SpacetimePt4 → ℝ :=
    fun μ ν i => waveSpatialFlux4 (fun r => (G r)⁻¹) (u μ ν) i
  let L : ℝ := (126 / 125 : ℝ) * r₀ + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hu_cd2_at : ∀ q ∈ V_good, ∀ μ ν : Fin 4, ContDiffAt ℝ 2 (u μ ν) q := fun q hq μ ν =>
    ((hG_cd2 μ ν).contDiffAt (hU.mem_nhds (hV_sub_U hq))).sub (hG₀_cd 2 μ ν).contDiffAt
  have hdu_cd1_at : ∀ q ∈ V_good, ∀ γ μ ν : Fin 4,
      ContDiffAt ℝ 1 (pderivE4 γ (u μ ν)) q := fun q hq γ μ ν =>
    (ContinuousLinearMap.apply ℝ ℝ (basisE4 γ)).contDiff.contDiffAt.comp q
      ((hu_cd2_at q hq μ ν).fderiv_right (by norm_num))
  have he_cd1_at : ∀ μ ν : Fin 4, ∀ q ∈ V_good, ContDiffAt ℝ 1 (e_fn μ ν) q := by
    intro μ ν q hq
    have hqU := hV_sub_U hq
    unfold e_fn waveEnergyDensity4
    exact ((((hB_cd1_at q hqU 0 0).neg).mul ((hdu_cd1_at q hq 0 μ ν).pow 2)).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
        (((hB_cd1_at q hqU i.succ j.succ).mul (hdu_cd1_at q hq i.succ μ ν)).mul
          (hdu_cd1_at q hq j.succ μ ν)))).add
      (((hu_cd2_at q hq μ ν).of_le (by norm_num)).pow 2)
  have hP_cd1_at : ∀ (μ ν : Fin 4) (i : Fin 3), ∀ q ∈ V_good,
      ContDiffAt ℝ 1 (P_fn μ ν i) q := by
    intro μ ν i q hq
    have hqU := hV_sub_U hq
    unfold P_fn waveSpatialFlux4
    exact (((contDiffAt_const.mul (hB_cd1_at q hqU 0 i.succ)).mul
      ((hdu_cd1_at q hq 0 μ ν).pow 2)).sub
      (contDiffAt_const.mul (ContDiffAt.sum fun j _ =>
        (((hB_cd1_at q hqU i.succ j.succ).mul (hdu_cd1_at q hq 0 μ ν)).mul
          (hdu_cd1_at q hq j.succ μ ν)))))
  have he_diff : ∀ μ ν : Fin 4, ∀ q ∈ V_good, DifferentiableAt ℝ (e_fn μ ν) q :=
    fun μ ν q hq => (he_cd1_at μ ν q hq).differentiableAt one_ne_zero
  have hP_diff : ∀ (μ ν : Fin 4) (i : Fin 3), ∀ q ∈ V_good,
      DifferentiableAt ℝ (P_fn μ ν i) q :=
    fun μ ν i q hq => (hP_cd1_at μ ν i q hq).differentiableAt one_ne_zero
  have hde_contOn : ∀ μ ν α : Fin 4, ContinuousOn (pderivE4 α (e_fn μ ν)) V_good := by
    intro μ ν α q hq
    have hdf : ContDiffAt ℝ 0 (fderiv ℝ (e_fn μ ν)) q :=
      (he_cd1_at μ ν q hq).fderiv_right (by norm_num)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).continuous.continuousAt).comp
      hdf.continuousAt).continuousWithinAt
  have hdP_contOn : ∀ (μ ν : Fin 4) (i : Fin 3) (α : Fin 4),
      ContinuousOn (pderivE4 α (P_fn μ ν i)) V_good := by
    intro μ ν i α q hq
    have hdf : ContDiffAt ℝ 0 (fderiv ℝ (P_fn μ ν i)) q :=
      (hP_cd1_at μ ν i q hq).fderiv_right (by norm_num)
    exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 α)).continuous.continuousAt).comp
      hdf.continuousAt).continuousWithinAt
  have hcalc_e := fun (μ ν : Fin 4) =>
    cutoff_mul_calculus4 hΦ_cont hΦ_diff hdΦ_cont hV_good_open hcov_τ₁
      (he_diff μ ν) (hde_contOn μ ν)
  have hcalc_P := fun (μ ν : Fin 4) (i : Fin 3) =>
    cutoff_mul_calculus4 hΦ_cont hΦ_diff hdΦ_cont hV_good_open hcov_τ₁
      (hP_diff μ ν i) (hdP_contOn μ ν i)
  let F_e : Fin 4 → Fin 4 → ℝ → ℝ → ℝ → ℝ → ℝ := fun μ ν τ x₁ x₂ x₃ =>
    coneCutoff (Φ (mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃))) *
      e_fn μ ν (mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃))
  let F_e' : Fin 4 → Fin 4 → ℝ → ℝ → ℝ → ℝ → ℝ := fun μ ν τ x₁ x₂ x₃ =>
    let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
    coneCutoff (Φ q) * pderivE4 0 (e_fn μ ν) q +
      (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q
  let E : ℝ → ℝ := fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4, boxIntegral3 L (F_e μ ν τ)
  let E_deriv : ℝ → ℝ := fun τ => ∑ μ : Fin 4, ∑ ν : Fin 4, boxIntegral3 L (F_e' μ ν τ)
  have hE_contOn : ContinuousOn E (Icc 0 τ₁) :=
    continuousOn_sum_fin4 fun μ => continuousOn_sum_fin4 fun ν =>
      continuousOn_boxIntegral3 (hcalc_e μ ν).1
  have hE_hasDeriv : ∀ τ ∈ Ioo 0 τ₁, HasDerivAt E (E_deriv τ) τ := by
    intro τ hτ
    refine hasDerivAt_sum_fin4 fun μ => hasDerivAt_sum_fin4 fun ν => ?_
    refine hasDerivAt_boxIntegral3 (hcalc_e μ ν).1 ((hcalc_e μ ν).2 0).1
      (fun s hs x₁ x₂ x₃ => ?_) hτ
    let q := mkSpacetimePt4 s (mkVec3Coord x₁ x₂ x₃)
    have hq0 : q 0 ∈ Icc 0 τ₁ := by simp [q, Set.Ioo_subset_Icc_self hs]
    have hd0 := ((hcalc_e μ ν).2 0).2 q hq0
    have hshift : HasDerivAt (fun t : ℝ => t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hd0' : HasDerivAt
        (fun r : ℝ => coneCutoff (Φ (q + r • basisE4 0)) * e_fn μ ν (q + r • basisE4 0))
        (F_e' μ ν s x₁ x₂ x₃) (s - s) := by
      rw [sub_self]; exact hd0
    have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - s) s hd0' hshift
    have hfn_eq : ((fun r : ℝ => coneCutoff (Φ (q + r • basisE4 0)) * e_fn μ ν (q + r • basisE4 0)) ∘
        fun t : ℝ => t - s) =
        fun t : ℝ => F_e μ ν t x₁ x₂ x₃ := by
      ext t
      dsimp only [Function.comp_def, F_e]
      have hpt : q + (t - s) • basisE4 0 = mkSpacetimePt4 t (mkVec3Coord x₁ x₂ x₃) := by
        rw [mkSpacetimePt4_add_basisE4_zero]; congr 1; ring
      rw [hpt]
    rw [← hfn_eq]
    simpa only [mul_one] using hcomp
  have hE_zero : E 0 = 0 := by
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
    have hzero_fn : F_e μ ν 0 = fun _ _ _ => 0 := by
      ext x₁ x₂ x₃
      let q := mkSpacetimePt4 0 (mkVec3Coord x₁ x₂ x₃)
      by_cases hΦq : 0 < Φ q
      · have hx_Ω : mkVec3Coord x₁ x₂ x₃ ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀) := by
          have hsp := (conePhi_nonneg_subset_DoD hr₀ hT_nn hcone
            (by simp [q]) (by simp [q, hT_nn]) (le_of_lt hΦq)).2
          simpa [q, Metric.mem_ball, dist_zero_right] using hsp
        have hj := hjet0 _ hx_Ω
        have hu0 : u μ ν q = 0 := by
          dsimp [u, q]; rw [congr_fun (congr_fun hj.1 μ) ν, sub_self]
        have hdu0 : ∀ α : Fin 4, pderivE4 α (u μ ν) q = 0 := by
          intro α
          have hqU := hΩ_sub _ hx_Ω
          have hdG : DifferentiableAt ℝ (fun r => G r μ ν) q :=
            ((hG_cd1 μ ν).contDiffAt (hU.mem_nhds hqU)).differentiableAt one_ne_zero
          have hdG₀ : DifferentiableAt ℝ (fun r => kasnerWaveMetric4 c r₀ r μ ν) q :=
            (hG₀_cd 1 μ ν).contDiffAt.differentiableAt one_ne_zero
          change pderivE4 α (fun r => G r μ ν - kasnerWaveMetric4 c r₀ r μ ν) q = 0
          rw [pderivE4_sub hdG hdG₀ α, hj.2 α μ ν, sub_self]
        have he0 : e_fn μ ν q = 0 := by
          unfold e_fn waveEnergyDensity4
          simp only [hu0, hdu0, sq, mul_zero, Finset.sum_const_zero, add_zero]
        change coneCutoff (Φ q) * e_fn μ ν q = 0
        rw [he0, mul_zero]
      · have hW0 : coneCutoff (Φ q) = 0 := coneCutoff_eq_zero_of_le_zero (not_lt.mp hΦq)
        change coneCutoff (Φ q) * e_fn μ ν q = 0
        rw [hW0, zero_mul]
    rw [hzero_fn, boxIntegral3_zero]
  have hFe_nonneg : ∀ (μ ν : Fin 4), ∀ τ ∈ Icc 0 τ₁, ∀ x₁ x₂ x₃ : ℝ,
      0 ≤ F_e μ ν τ x₁ x₂ x₃ := by
    intro μ ν τ hτ x₁ x₂ x₃
    let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
    by_cases hΦq : 0 < Φ q
    · have hqV : q ∈ V_good := hcov_τ₁ q (by simp [q, hτ]) (le_of_lt hΦq)
      have hco := (hcoerc_cone q (G q)⁻¹ (u μ ν)
        (fun i => (spatialPart4 q i - x_star i) / regSpatial4 (slack / 16) x_star q)
        (by simp [q, hτ.1]) (by simp [q]; exact hτ.2.trans hτ₁_le_T)
        (hV_εB q hqV) (hxi_Φ q)).1
      rw [waveEnergyDensity4_const_eq (fun r => (G r)⁻¹)] at hco
      have he_nn : 0 ≤ e_fn μ ν q :=
        le_trans (mul_nonneg (by positivity)
          (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) hco
      exact mul_nonneg (coneCutoff_nonneg _) he_nn
    · have hW0 : coneCutoff (Φ q) = 0 := coneCutoff_eq_zero_of_le_zero (not_lt.mp hΦq)
      change 0 ≤ coneCutoff (Φ q) * e_fn μ ν q
      rw [hW0, zero_mul]
  have hE_nonneg : ∀ τ ∈ Icc 0 τ₁, 0 ≤ E τ := by
    intro τ hτ
    refine Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
    have hc_slice : Continuous (fun p : ℝ × ℝ × ℝ => F_e μ ν τ p.1 p.2.1 p.2.2) :=
      continuous_slice_of_Icc3 (F := F_e μ ν) (hcalc_e μ ν).1 hτ
    exact boxIntegral3_nonneg (le_of_lt hL_pos) hc_slice (hFe_nonneg μ ν τ hτ)
  have hspatial_zero : ∀ (μ ν : Fin 4) (i : Fin 3), ∀ τ ∈ Ioo 0 τ₁,
      boxIntegral3 L (fun x₁ x₂ x₃ =>
        let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
        coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
          (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q) = 0 := by
    intro μ ν i τ hτ
    have hτ_Icc : τ ∈ Icc 0 τ₁ := Set.Ioo_subset_Icc_self hτ
    let P_sp : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ x₃ =>
      coneCutoff (Φ (mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃))) *
        P_fn μ ν i (mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃))
    let P_sp' : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ x₃ =>
      let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
      coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
        (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q
    have hcP : Continuous (fun p : ℝ × ℝ × ℝ => P_sp p.1 p.2.1 p.2.2) :=
      continuous_slice_of_Icc3 (F := fun s x₁ x₂ x₃ =>
        coneCutoff (Φ (mkSpacetimePt4 s (mkVec3Coord x₁ x₂ x₃))) *
          P_fn μ ν i (mkSpacetimePt4 s (mkVec3Coord x₁ x₂ x₃)))
        (hcalc_P μ ν i).1 hτ_Icc
    have hcP' : Continuous (fun p : ℝ × ℝ × ℝ => P_sp' p.1 p.2.1 p.2.2) :=
      continuous_slice_of_Icc3 (F := fun s x₁ x₂ x₃ =>
        let q := mkSpacetimePt4 s (mkVec3Coord x₁ x₂ x₃)
        coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
          (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q)
        ((hcalc_P μ ν i).2 i.succ).1 hτ_Icc
    have hbdry_zero : ∀ (x₁ x₂ x₃ : ℝ),
        (|x₁| = L ∨ |x₂| = L ∨ |x₃| = L) → P_sp x₁ x₂ x₃ = 0 := by
      intro x₁ x₂ x₃ hface
      let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
      have hnorm_ge : L ≤ ‖spatialPart4 q‖ := by
        have hsq : L ^ 2 ≤ ‖spatialPart4 q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          have hc0 : (spatialPart4 q 0) ^ 2 = |x₁| ^ 2 := by rw [sq_abs]; rfl
          have hc1 : (spatialPart4 q 1) ^ 2 = |x₂| ^ 2 := by rw [sq_abs]; rfl
          have hc2 : (spatialPart4 q 2) ^ 2 = |x₃| ^ 2 := by rw [sq_abs]; rfl
          rw [hc0, hc1, hc2]
          rcases hface with h1 | h2 | h3
          · rw [h1]; linarith [sq_nonneg |x₂|, sq_nonneg |x₃|]
          · rw [h2]; linarith [sq_nonneg |x₁|, sq_nonneg |x₃|]
          · rw [h3]; linarith [sq_nonneg |x₁|, sq_nonneg |x₂|]
        rw [← Real.sqrt_sq (le_of_lt hL_pos), ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      have hΦ_neg : Φ q < 0 := by
        by_contra hge; push Not at hge
        have hlt := (conePhi_nonneg_subset_DoD hr₀ hT_nn hcone
          (by simp [q, hτ_Icc.1]) (by simp [q]; exact hτ_Icc.2.trans hτ₁_le_T) hge).2
        dsimp [L] at hnorm_ge
        linarith
      have hW0 : coneCutoff (Φ q) = 0 := coneCutoff_eq_zero_of_le_zero (le_of_lt hΦ_neg)
      change coneCutoff (Φ q) * P_fn μ ν i q = 0
      rw [hW0, zero_mul]
    refine boxIntegral3_spatial_deriv_eq_zero hcP hcP' i ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    · intro hi x₁ x₂ x₃; subst hi
      let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
      have hd0 := ((hcalc_P μ ν 0).2 1).2 q (by simp [q, hτ_Icc])
      have hshift : HasDerivAt (fun s : ℝ => s - x₁) 1 x₁ := by
        simpa using (hasDerivAt_id x₁).sub_const x₁
      have hd0' : HasDerivAt
          (fun r : ℝ => coneCutoff (Φ (q + r • basisE4 1)) * P_fn μ ν 0 (q + r • basisE4 1))
          (P_sp' x₁ x₂ x₃) (x₁ - x₁) := by
        rw [sub_self]; exact hd0
      have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - x₁) x₁ hd0' hshift
      have hfn_eq : ((fun r : ℝ => coneCutoff (Φ (q + r • basisE4 1)) *
          P_fn μ ν 0 (q + r • basisE4 1)) ∘ fun s : ℝ => s - x₁) = fun s => P_sp s x₂ x₃ := by
        ext s
        dsimp only [Function.comp_def, P_sp]
        have hpt : q + (s - x₁) • basisE4 1 = mkSpacetimePt4 τ (mkVec3Coord s x₂ x₃) := by
          ext γ; fin_cases γ <;> simp [q, mkSpacetimePt4, mkVec3Coord, basisE4]
        rw [hpt]
      rw [← hfn_eq]; simpa only [mul_one] using hcomp
    · intro hi x₁ x₂ x₃; subst hi
      let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
      have hd0 := ((hcalc_P μ ν 1).2 2).2 q (by simp [q, hτ_Icc])
      have hshift : HasDerivAt (fun s : ℝ => s - x₂) 1 x₂ := by
        simpa using (hasDerivAt_id x₂).sub_const x₂
      have hd0' : HasDerivAt
          (fun r : ℝ => coneCutoff (Φ (q + r • basisE4 2)) * P_fn μ ν 1 (q + r • basisE4 2))
          (P_sp' x₁ x₂ x₃) (x₂ - x₂) := by
        rw [sub_self]; exact hd0
      have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - x₂) x₂ hd0' hshift
      have hfn_eq : ((fun r : ℝ => coneCutoff (Φ (q + r • basisE4 2)) *
          P_fn μ ν 1 (q + r • basisE4 2)) ∘ fun s : ℝ => s - x₂) = fun s => P_sp x₁ s x₃ := by
        ext s
        dsimp only [Function.comp_def, P_sp]
        have hpt : q + (s - x₂) • basisE4 2 = mkSpacetimePt4 τ (mkVec3Coord x₁ s x₃) := by
          ext γ; fin_cases γ <;> simp [q, mkSpacetimePt4, mkVec3Coord, basisE4]
        rw [hpt]
      rw [← hfn_eq]; simpa only [mul_one] using hcomp
    · intro hi x₁ x₂ x₃; subst hi
      let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
      have hd0 : HasDerivAt
          (fun r : ℝ => coneCutoff (Φ (q + r • basisE4 3)) * P_fn μ ν 2 (q + r • basisE4 3))
          (P_sp' x₁ x₂ x₃) 0 := ((hcalc_P μ ν 2).2 (Fin.succ 2)).2 q (by simp [q, hτ_Icc])
      have hshift : HasDerivAt (fun s : ℝ => s - x₃) 1 x₃ := by
        simpa using (hasDerivAt_id x₃).sub_const x₃
      have hd0' : HasDerivAt
          (fun r : ℝ => coneCutoff (Φ (q + r • basisE4 3)) * P_fn μ ν 2 (q + r • basisE4 3))
          (P_sp' x₁ x₂ x₃) (x₃ - x₃) := by
        rw [sub_self]; exact hd0
      have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - x₃) x₃ hd0' hshift
      have hfn_eq : ((fun r : ℝ => coneCutoff (Φ (q + r • basisE4 3)) *
          P_fn μ ν 2 (q + r • basisE4 3)) ∘ fun s : ℝ => s - x₃) = fun s => P_sp x₁ x₂ s := by
        ext s
        dsimp only [Function.comp_def, P_sp]
        have hpt : q + (s - x₃) • basisE4 3 = mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ s) := by
          ext γ; fin_cases γ <;> simp [q, mkSpacetimePt4, mkVec3Coord, basisE4]
        rw [hpt]
      rw [← hfn_eq]; simpa only [mul_one] using hcomp
    · intro _ x₂ x₃
      exact ⟨hbdry_zero L x₂ x₃ (Or.inl (abs_of_pos hL_pos)),
             hbdry_zero (-L) x₂ x₃ (Or.inl (by rw [abs_neg, abs_of_pos hL_pos]))⟩
    · intro _ x₁ x₃
      exact ⟨hbdry_zero x₁ L x₃ (Or.inr (Or.inl (abs_of_pos hL_pos))),
             hbdry_zero x₁ (-L) x₃ (Or.inr (Or.inl (by rw [abs_neg, abs_of_pos hL_pos])))⟩
    · intro _ x₁ x₂
      exact ⟨hbdry_zero x₁ x₂ L (Or.inr (Or.inr (abs_of_pos hL_pos))),
             hbdry_zero x₁ x₂ (-L) (Or.inr (Or.inr (by rw [abs_neg, abs_of_pos hL_pos])))⟩
  let C_gron : ℝ := (600000000 * M ^ 7) * (2 / m₀)
  have hE_gron : ∀ τ ∈ Ioo 0 τ₁, E_deriv τ ≤ C_gron * E τ := by
    intro τ hτ
    have hτ_Icc : τ ∈ Icc 0 τ₁ := Set.Ioo_subset_Icc_self hτ
    have hc_Fe : ∀ μ ν : Fin 4, Continuous (fun p : ℝ × ℝ × ℝ => F_e μ ν τ p.1 p.2.1 p.2.2) :=
      fun μ ν => continuous_slice_of_Icc3 (F := F_e μ ν) (hcalc_e μ ν).1 hτ_Icc
    have hc_Fe' : ∀ μ ν : Fin 4, Continuous (fun p : ℝ × ℝ × ℝ => F_e' μ ν τ p.1 p.2.1 p.2.2) :=
      fun μ ν => continuous_slice_of_Icc3 (F := F_e' μ ν) ((hcalc_e μ ν).2 0).1 hτ_Icc
    have hc_FP' : ∀ (μ ν : Fin 4) (i : Fin 3), Continuous (fun p : ℝ × ℝ × ℝ =>
        let q := mkSpacetimePt4 τ (mkVec3Coord p.1 p.2.1 p.2.2)
        coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
          (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q) :=
      fun μ ν i => continuous_slice_of_Icc3 (F := fun s x₁ x₂ x₃ =>
        let q := mkSpacetimePt4 s (mkVec3Coord x₁ x₂ x₃)
        coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
          (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q)
        ((hcalc_P μ ν i).2 i.succ).1 hτ_Icc
    have hLHS_eq : E_deriv τ = boxIntegral3 L (fun x₁ x₂ x₃ =>
        let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((coneCutoff (Φ q) * pderivE4 0 (e_fn μ ν) q +
              (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q) +
            ∑ i : Fin 3, (coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
              (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q))) := by
      have h1 : boxIntegral3 L (fun x₁ x₂ x₃ =>
          let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            ((coneCutoff (Φ q) * pderivE4 0 (e_fn μ ν) q +
                (coneCutoffDeriv (Φ q) * pderivE4 0 Φ q) * e_fn μ ν q) +
              ∑ i : Fin 3, (coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
                (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q))) =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (boxIntegral3 L (F_e' μ ν τ) +
              ∑ i : Fin 3, boxIntegral3 L (fun x₁ x₂ x₃ =>
                let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
                coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
                  (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q)) := by
        rw [boxIntegral3_finset_sum Finset.univ (fun μ _ =>
          continuous_finsetSum Finset.univ fun ν _ =>
            (hc_Fe' μ ν).add (continuous_finsetSum Finset.univ fun i _ => hc_FP' μ ν i))]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [boxIntegral3_finset_sum Finset.univ (fun ν _ =>
          (hc_Fe' μ ν).add (continuous_finsetSum Finset.univ fun i _ => hc_FP' μ ν i))]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [boxIntegral3_add (hc_Fe' μ ν)
              (continuous_finsetSum Finset.univ fun i _ => hc_FP' μ ν i),
            boxIntegral3_finset_sum Finset.univ (fun i _ => hc_FP' μ ν i)]
      rw [h1]
      dsimp [E_deriv]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      have hz : (∑ i : Fin 3, boxIntegral3 L (fun x₁ x₂ x₃ =>
          let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
          coneCutoff (Φ q) * pderivE4 i.succ (P_fn μ ν i) q +
            (coneCutoffDeriv (Φ q) * pderivE4 i.succ Φ q) * P_fn μ ν i q)) = 0 :=
        Finset.sum_eq_zero fun i _ => hspatial_zero μ ν i τ hτ
      rw [hz, add_zero]
    have hRHS_eq : C_gron * E τ = boxIntegral3 L (fun x₁ x₂ x₃ =>
        C_gron * ∑ μ : Fin 4, ∑ ν : Fin 4, F_e μ ν τ x₁ x₂ x₃) := by
      dsimp only [E]
      rw [boxIntegral3_const_mul,
          boxIntegral3_finset_sum Finset.univ (fun μ _ =>
            continuous_finsetSum Finset.univ fun ν _ => hc_Fe μ ν)]
      congr 1
      exact Finset.sum_congr rfl fun μ _ =>
        (boxIntegral3_finset_sum (L := L) Finset.univ (fun ν _ => hc_Fe μ ν)).symm
    rw [hLHS_eq, hRHS_eq]
    refine boxIntegral3_mono (le_of_lt hL_pos)
      (continuous_finsetSum Finset.univ fun μ _ =>
        continuous_finsetSum Finset.univ fun ν _ =>
          (hc_Fe' μ ν).add (continuous_finsetSum Finset.univ fun i _ => hc_FP' μ ν i))
      (continuous_const.mul (continuous_finsetSum Finset.univ fun μ _ =>
        continuous_finsetSum Finset.univ fun ν _ => hc_Fe μ ν))
      (fun x₁ x₂ x₃ => ?_)
    let q := mkSpacetimePt4 τ (mkVec3Coord x₁ x₂ x₃)
    exact wave_cone_pointwise_gronwall_bound hU hc hr₀ hT_nn hslack_pos hM_ge1 hm₀_pos
      hG_vac hG_cd2 hG_harm hcoerc_cone
      (by simp [hτ_Icc.1]) (by simp; exact hτ_Icc.2.trans hτ₁_le_T)
      (fun hΦq =>
        let hqV := hcov_τ₁ q (by simp [q, hτ_Icc]) (le_of_lt hΦq)
        ⟨hV_sub_U hqV, hV_εB q hqV, (hV_M q hqV).1, (hV_M q hqV).2.1, (hV_M q hqV).2.2⟩)
  let g_gron : ℝ → ℝ := fun τ => Real.exp (-C_gron * τ) * E τ
  have hg_contOn : ContinuousOn g_gron (Icc 0 τ₁) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_contOn
  have hg_hasDeriv : ∀ τ ∈ Ioo 0 τ₁,
      HasDerivAt g_gron (Real.exp (-C_gron * τ) * (E_deriv τ - C_gron * E τ)) τ := by
    intro τ hτ
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-C_gron * s))
        (Real.exp (-C_gron * τ) * (-C_gron)) τ := by
      have h1 : HasDerivAt (fun s : ℝ => -C_gron * s) (-C_gron) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-C_gron)
      simpa only [Function.comp_def] using
        HasDerivAt.comp τ (Real.hasDerivAt_exp (-C_gron * τ)) h1
    have hprod := hexp_d.mul (hE_hasDeriv τ hτ)
    exact hprod.congr_deriv (by ring)
  have hg_anti : AntitoneOn g_gron (Icc 0 τ₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ₁) hg_contOn
      (fun τ hτ => by
        rw [interior_Icc] at hτ
        exact (hg_hasDeriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [interior_Icc] at hτ
        rw [(hg_hasDeriv τ hτ).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
          (sub_nonpos.mpr (hE_gron τ hτ)))
  have hE_all_zero : ∀ τ ∈ Icc 0 τ₁, E τ = 0 := by
    intro τ hτ
    have hle0 : g_gron τ ≤ g_gron 0 := hg_anti ⟨le_rfl, le_of_lt hτ₁_pos⟩ hτ hτ.1
    have hg0 : g_gron 0 = 0 := by simp [g_gron, hE_zero]
    rw [hg0] at hle0
    have hge0 : 0 ≤ g_gron τ :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nonneg τ hτ)
    have hgt0 : g_gron τ = 0 := le_antisymm hle0 hge0
    exact (mul_eq_zero.mp hgt0).resolve_left (ne_of_gt (Real.exp_pos _))
  have hG_eq_pos_Φ : ∀ q : SpacetimePt4, q 0 ∈ Icc 0 τ₁ → 0 < Φ q →
      G q = kasnerWaveMetric4 c r₀ q := by
    intro q hq0 hΦ_pos
    have hqV : q ∈ V_good := hcov_τ₁ q hq0 (le_of_lt hΦ_pos)
    have hsp_lt := (conePhi_nonneg_subset_DoD hr₀ hT_nn hcone
      hq0.1 (hq0.2.trans hτ₁_le_T) (le_of_lt hΦ_pos)).2
    have hcoord_in : ∀ i : Fin 3, spatialPart4 q i ∈ Icc (-L) L := by
      intro i
      have hsq_le : (spatialPart4 q i) ^ 2 ≤ ‖spatialPart4 q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (spatialPart4 q j)) (Finset.mem_univ i)
      have habs_le : |spatialPart4 q i| ≤ ‖spatialPart4 q‖ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq_le
      have hlt_L : |spatialPart4 q i| < L := lt_of_le_of_lt habs_le (by dsimp [L]; linarith)
      rw [abs_lt] at hlt_L
      exact ⟨le_of_lt hlt_L.1, le_of_lt hlt_L.2⟩
    ext μ ν
    have hbox_nn : ∀ μ' ν' : Fin 4, 0 ≤ boxIntegral3 L (F_e μ' ν' (q 0)) := fun μ' ν' =>
      boxIntegral3_nonneg (le_of_lt hL_pos)
        (continuous_slice_of_Icc3 (F := F_e μ' ν') (hcalc_e μ' ν').1 hq0)
        (hFe_nonneg μ' ν' (q 0) hq0)
    have hbox_zero : boxIntegral3 L (F_e μ ν (q 0)) = 0 := by
      have hsum0 : ∑ μ' : Fin 4, ∑ ν' : Fin 4, boxIntegral3 L (F_e μ' ν' (q 0)) = 0 :=
        hE_all_zero (q 0) hq0
      have hle1 : boxIntegral3 L (F_e μ ν (q 0)) ≤
          ∑ ν' : Fin 4, boxIntegral3 L (F_e μ ν' (q 0)) :=
        Finset.single_le_sum (fun ν' _ => hbox_nn μ ν') (Finset.mem_univ ν)
      have hle2 : ∑ ν' : Fin 4, boxIntegral3 L (F_e μ ν' (q 0)) ≤
          ∑ μ' : Fin 4, ∑ ν' : Fin 4, boxIntegral3 L (F_e μ' ν' (q 0)) :=
        Finset.single_le_sum
          (fun μ' _ => Finset.sum_nonneg fun ν' _ => hbox_nn μ' ν') (Finset.mem_univ μ)
      linarith [hbox_nn μ ν]
    have hpt0 := boxIntegral3_eq_zero_of_nonneg hL_pos
      (continuous_slice_of_Icc3 (F := F_e μ ν) (hcalc_e μ ν).1 hq0)
      (hFe_nonneg μ ν (q 0) hq0) hbox_zero
      (spatialPart4 q 0) (hcoord_in 0)
      (spatialPart4 q 1) (hcoord_in 1)
      (spatialPart4 q 2) (hcoord_in 2)
    have hq_rebuild : mkSpacetimePt4 (q 0)
        (mkVec3Coord (spatialPart4 q 0) (spatialPart4 q 1) (spatialPart4 q 2)) = q := by
      rw [eq_mkVec3Coord_self, eq_mkSpacetimePt4_self]
    dsimp only [F_e] at hpt0
    rw [hq_rebuild] at hpt0
    have hW_pos : 0 < coneCutoff (Φ q) := (coneCutoff_pos_iff (Φ q)).mpr hΦ_pos
    have he_q0 : e_fn μ ν q = 0 := (mul_eq_zero.mp hpt0).resolve_left (ne_of_gt hW_pos)
    have hco := (hcoerc_cone q (G q)⁻¹ (u μ ν)
      (fun i => (spatialPart4 q i - x_star i) / regSpatial4 (slack / 16) x_star q)
      hq0.1 (hq0.2.trans hτ₁_le_T) (hV_εB q hqV) (hxi_Φ q)).1
    rw [waveEnergyDensity4_const_eq (fun r => (G r)⁻¹)] at hco
    change _ ≤ e_fn μ ν q at hco
    rw [he_q0] at hco
    have hdu_nn : 0 ≤ ∑ α : Fin 4, (pderivE4 α (u μ ν) q) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hu_sq_le0 : (u μ ν q) ^ 2 ≤ 0 := by
      by_contra hpos; push Not at hpos
      have : 0 < (m₀ / 2) * ((u μ ν q) ^ 2 + ∑ α : Fin 4, (pderivE4 α (u μ ν) q) ^ 2) :=
        mul_pos (half_pos hm₀_pos) (by linarith)
      linarith
    have hu_eq0 : u μ ν q = 0 := sq_eq_zero_iff.mp (le_antisymm hu_sq_le0 (sq_nonneg _))
    dsimp [u] at hu_eq0
    linarith
  -- Extend from `{0 < Φ q}` to `{0 ≤ Φ q}` on `Icc 0 τ₁` via radial segment `lam → 0⁺`:
  intro q hq0 hΦq
  ext μ ν
  let γ_rad : ℝ → SpacetimePt4 := fun lam =>
    mkSpacetimePt4 (q 0) ((1 - lam) • spatialPart4 q + lam • x_star)
  have hγ_cont : Continuous γ_rad := by
    have hEq : γ_rad = fun lam =>
        mkSpacetimePt4 (q 0) (mkVec3Coord
          ((1 - lam) * spatialPart4 q 0 + lam * x_star 0)
          ((1 - lam) * spatialPart4 q 1 + lam * x_star 1)
          ((1 - lam) * spatialPart4 q 2 + lam * x_star 2)) := by
      ext lam γ; fin_cases γ <;>
        simp [γ_rad, mkSpacetimePt4, mkVec3Coord, spatialPart4]
    rw [hEq]
    exact continuous_mkSpacetimeCoord.comp (Continuous.prodMk continuous_const
      (Continuous.prodMk
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))
        (Continuous.prodMk
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const))
          (((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)))))
  have hγ0 : γ_rad 0 = q := by
    dsimp [γ_rad]; simp [eq_mkSpacetimePt4_self]
  have hqU : q ∈ U := hV_sub_U (hcov_τ₁ q hq0 hΦq)
  have htend_G : Filter.Tendsto (fun lam => G (γ_rad lam) μ ν)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 (G q μ ν)) := by
    have hcAt : ContinuousAt (fun r => G r μ ν) (γ_rad 0) := by
      rw [hγ0]; exact (hG_cd1 μ ν).continuousOn.continuousAt (hU.mem_nhds hqU)
    have ht1 := (ContinuousAt.comp (g := fun r => G r μ ν) (f := γ_rad)
      hcAt hγ_cont.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))
    dsimp only [Function.comp_def] at ht1
    rwa [hγ0] at ht1
  have htend_G₀ : Filter.Tendsto (fun lam => kasnerWaveMetric4 c r₀ (γ_rad lam) μ ν)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 (kasnerWaveMetric4 c r₀ q μ ν)) := by
    have h1 := ((hG₀_cd 0 μ ν).continuous.comp hγ_cont).continuousAt (x := 0).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo 0 1))
    dsimp only [Function.comp_def] at h1
    rwa [hγ0] at h1
  have hev_eq : (fun lam => G (γ_rad lam) μ ν) =ᶠ[nhdsWithin (0 : ℝ) (Ioo 0 1)]
      fun lam => kasnerWaveMetric4 c r₀ (γ_rad lam) μ ν := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hΦ_lam : 0 < Φ (γ_rad lam) :=
      conePhi_radial_pos hr₀ hT_nn hslack_pos (hq0.2.trans hτ₁_le_T) hΦq hlam.1 hlam.2
    have h0_lam : (γ_rad lam) 0 ∈ Icc 0 τ₁ := by
      simp [γ_rad, hq0.1, hq0.2]
    exact congr_fun (congr_fun (hG_eq_pos_Φ (γ_rad lam) h0_lam hΦ_lam) μ) ν
  have : (nhdsWithin (0 : ℝ) (Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  exact tendsto_nhds_unique (htend_G.congr' hev_eq) htend_G₀

/-- **Wave-gauge Einstein vacuum uniqueness on `kasnerWaveFutureDoD4 r₀`**:
Any `C²` 4D Lorentzian Einstein vacuum metric `G` (`Ric^{(4)}(G) = 0`) on an open spacetime set
`U ⊆ ℝ^{1+3}` satisfying the harmonic/wave coordinate condition `harmonicGaugeVec4 G = 0` on `U`
and inducing the synchronous flat-Kasner initial data `(flatScaledMetric3 c, kasnerCoreSecondFund3 c r₀)`
on `{0} × B(0, (126 / 125) r₀) ⊆ U` coincides identically with `kasnerWaveMetric4 c r₀` at every
point `q_star ∈ kasnerWaveFutureDoD4 r₀` whose past slab `{q ∈ kasnerWaveFutureDoD4 r₀ | q 0 ≤ q_star 0}`
is contained in `U`. -/
theorem einstein_vacuum_wave_gauge_uniqueness_kasnerDoD4
    {G : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hG_vac : SatisfiesEinsteinVacuum4 G U)
    (hG_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U)
    (hG_harm : ∀ r ∈ U, ∀ ρ : Fin 4, harmonicGaugeVec4 G r ρ = 0)
    (hΩ_sub : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀), mkSpacetimePt4 0 x ∈ U)
    (hind_G : InducesSynchronousData3 G c (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀)
      (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)))
    {q_star : SpacetimePt4} (hq_star : q_star ∈ kasnerWaveFutureDoD4 r₀)
    (hcone_sub : {q ∈ kasnerWaveFutureDoD4 r₀ | q 0 ≤ q_star 0} ⊆ U) :
    G q_star = kasnerWaveMetric4 c r₀ q_star := by
  let Ω : Set Vec3 := Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)
  let G₀ : Sym2Field4 := kasnerWaveMetric4 c r₀
  have hind_K_univ := inducesSynchronousData3_kasnerWaveMetric4 hc hr₀
  have hind_K : InducesSynchronousData3 G₀ c (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀) Ω :=
    { c_pos := hc
      lapse_eq := fun x _ => hind_K_univ.lapse_eq x trivial
      shift_eq := fun x _ i => hind_K_univ.shift_eq x trivial i
      metric_eq := fun x _ i j => hind_K_univ.metric_eq x trivial i j
      secondFund_eq := fun x _ i j => hind_K_univ.secondFund_eq x trivial i j }
  have hG_cd1 : ∀ α β : Fin 4, ContDiffOn ℝ 1 (fun r => G r α β) U :=
    fun α β => (hG_cd2 α β).of_le (by norm_num)
  have hjet0 := initial_jet1_eq_of_wave_gauge4 hU hc hr₀ Metric.isOpen_ball hΩ_sub
    hG_vac.lorentzian.symm hG_cd1
    (fun x hx ρ => hG_harm _ (hΩ_sub x hx) ρ) hind_G hind_K
  rcases eq_or_lt_of_le hq_star.1 with hT0 | hT_pos
  · have hx_mem : spatialPart4 q_star ∈ Ω := by
      have h2 := hq_star.2
      rw [← hT0] at h2
      simp only [zero_div, neg_zero, Real.exp_zero, sub_self, mul_zero, add_zero] at h2
      simpa [Ω, Metric.mem_ball, dist_zero_right] using h2
    have hq_eq : mkSpacetimePt4 0 (spatialPart4 q_star) = q_star := by
      rw [hT0]; exact eq_mkSpacetimePt4_self q_star
    rw [← hq_eq]
    exact (hjet0 _ hx_mem).1
  · let T_star : ℝ := q_star 0
    let x_star : Vec3 := spatialPart4 q_star
    have hT_nn : 0 ≤ T_star := le_of_lt hT_pos
    let slack : ℝ := (126 / 125 : ℝ) * r₀ - (‖x_star‖ + r₀ * (1 - Real.exp (-(T_star / r₀))))
    have hslack_pos : 0 < slack := sub_pos.mpr hq_star.2
    let η : ℝ := slack / (4 * (T_star + 1))
    have hη_pos : 0 < η := by dsimp [η]; positivity
    let Φ : SpacetimePt4 → ℝ := conePhi r₀ T_star slack x_star
    let K_compact : Set SpacetimePt4 := {q : SpacetimePt4 | q 0 ∈ Icc 0 T_star ∧ 0 ≤ Φ q}
    have hK_compact : IsCompact K_compact := isCompact_conePhi_slab hr₀ hT_nn hq_star.2
    have hK_sub_U : K_compact ⊆ U := fun q hq =>
      hcone_sub ⟨(conePhi_nonneg_subset_DoD hr₀ hT_nn hq_star.2 hq.1.1 hq.1.2 hq.2).1, hq.1.2⟩
    have hex_rad : ∀ q : SpacetimePt4, ∃ rq : ℝ, 0 < rq ∧ (q ∈ K_compact → Metric.closedBall q rq ⊆ U) := by
      intro q
      by_cases hq : q ∈ K_compact
      · obtain ⟨rq, hrq_pos, hrq_sub⟩ :=
          Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hK_sub_U hq))
        exact ⟨rq, hrq_pos, fun _ => hrq_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hq h)⟩
    choose rad hrad_pos hrad_sub using hex_rad
    obtain ⟨F, hF_cov⟩ := hK_compact.elim_finite_subcover
      (fun q : ↥K_compact => Metric.ball q.1 (rad q.1))
      (fun _ => Metric.isOpen_ball)
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hrad_pos q)⟩)
    let V_U : Set SpacetimePt4 := ⋃ q ∈ F, Metric.ball q.1 (rad q.1)
    let K_U : Set SpacetimePt4 := ⋃ q ∈ F, Metric.closedBall q.1 (rad q.1)
    have hVU_open : IsOpen V_U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hVU_sub_KU : V_U ⊆ K_U :=
      Set.iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall
    have hKU_compact : IsCompact K_U :=
      F.isCompact_biUnion fun q _ => isCompact_closedBall q.1 (rad q.1)
    have hKU_sub_U : K_U ⊆ U :=
      Set.iUnion₂_subset fun q _ => hrad_sub q.1 q.2
    have hG_det_ne : ∀ r ∈ U, (G r).det ≠ 0 :=
      fun r hr => ne_of_lt (hG_vac.lorentzian.det_neg r hr)
    have hG₀_lor := isLorentzianMetric4_kasnerWaveMetric4 (r₀ := r₀) hc
    have hG₀_det_ne : ∀ r : SpacetimePt4, (G₀ r).det ≠ 0 :=
      fun r => ne_of_lt (hG₀_lor.det_neg r trivial)
    have hB_cd1_at : ∀ r ∈ U, ∀ α β : Fin 4, ContDiffAt ℝ 1 (fun s => (G s)⁻¹ α β) r :=
      fun r hr α β => (contDiffAt_inv_sym2Field4
        (fun μ ν => (hG_cd2 μ ν).contDiffAt (hU.mem_nhds hr)) (hG_det_ne r hr) α β).of_le (by norm_num)
    have hB_cd2_at : ∀ r ∈ U, ∀ α β : Fin 4, ContDiffAt ℝ 2 (fun s => (G s)⁻¹ α β) r :=
      fun r hr α β => contDiffAt_inv_sym2Field4
        (fun μ ν => (hG_cd2 μ ν).contDiffAt (hU.mem_nhds hr)) (hG_det_ne r hr) α β
    have hdG_contOn : ∀ κ α β : Fin 4, ContinuousOn (pderivE4 κ (fun s => G s α β)) U := by
      intro κ α β r hr
      have hdf : ContDiffAt ℝ 1 (fderiv ℝ (fun s => G s α β)) r :=
        ((hG_cd2 α β).contDiffAt (hU.mem_nhds hr)).fderiv_right (by norm_num)
      exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 κ)).continuous.continuousAt).comp
        hdf.continuousAt).continuousWithinAt
    have hdB_contOn : ∀ κ α β : Fin 4, ContinuousOn (pderivE4 κ (fun s => (G s)⁻¹ α β)) U := by
      intro κ α β r hr
      have hdf : ContDiffAt ℝ 1 (fderiv ℝ (fun s => (G s)⁻¹ α β)) r :=
        (hB_cd2_at r hr α β).fderiv_right (by norm_num)
      exact (((ContinuousLinearMap.apply ℝ ℝ (basisE4 κ)).continuous.continuousAt).comp
        hdf.continuousAt).continuousWithinAt
    have hG₀_cd : ∀ (k : ℕ∞) (α β : Fin 4), ContDiff ℝ k (fun s => G₀ s α β) :=
      fun k α β => contDiff_kasnerWaveMetric4 c r₀ k α β
    have hdG₀_cont : ∀ κ α β : Fin 4, Continuous (pderivE4 κ (fun s => G₀ s α β)) := by
      intro κ α β
      exact (ContinuousLinearMap.apply ℝ ℝ (basisE4 κ)).continuous.comp
        ((hG₀_cd 2 α β).continuous_fderiv (by norm_num))
    have hddG₀_cont : ∀ κ η' α β : Fin 4,
        Continuous (pderivE4 κ (pderivE4 η' (fun s => G₀ s α β))) := by
      intro κ η' α β
      have hcd1 : ContDiff ℝ 1 (pderivE4 η' (fun s => G₀ s α β)) :=
        (ContinuousLinearMap.apply ℝ ℝ (basisE4 η')).contDiff.comp
          ((hG₀_cd 2 α β).fderiv_right (by norm_num))
      exact (ContinuousLinearMap.apply ℝ ℝ (basisE4 κ)).continuous.comp
        (hcd1.continuous_fderiv one_ne_zero)
    have hB₀_cont : ∀ α β : Fin 4, Continuous (fun s => (G₀ s)⁻¹ α β) := fun α β =>
      continuous_iff_continuousAt.mpr fun s =>
        (contDiffAt_inv_sym2Field4 (fun μ ν => (hG₀_cd 1 μ ν).contDiffAt)
          (hG₀_det_ne s) α β).continuousAt
    let bigMod : SpacetimePt4 → ℝ := fun r =>
      1 +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (|G r α β| + |(G r)⁻¹ α β| + |G₀ r α β| + |(G₀ r)⁻¹ α β|)) +
      (∑ κ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (|pderivE4 κ (fun s => G s α β) r| +
         |pderivE4 κ (fun s => (G s)⁻¹ α β) r| +
         |pderivE4 κ (fun s => G₀ s α β) r|)) +
      (∑ κ : Fin 4, ∑ η' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        |pderivE4 κ (pderivE4 η' (fun s => G₀ s α β)) r|)
    have hB_contOn : ∀ α β : Fin 4, ContinuousOn (fun s => (G s)⁻¹ α β) U :=
      fun α β r hr => (hB_cd1_at r hr α β).continuousAt.continuousWithinAt
    have hbig_contOn : ContinuousOn bigMod U := by
      refine ((continuousOn_const.add ?_).add ?_).add ?_
      · refine continuousOn_sum_fin4 fun α => continuousOn_sum_fin4 fun β => ?_
        exact ((((hG_cd1 α β).continuousOn.abs).add ((hB_contOn α β).abs)).add
          ((hG₀_cd 1 α β).continuous.continuousOn.abs)).add ((hB₀_cont α β).continuousOn.abs)
      · refine continuousOn_sum_fin4 fun κ => continuousOn_sum_fin4 fun α =>
          continuousOn_sum_fin4 fun β => ?_
        exact (((hdG_contOn κ α β).abs).add ((hdB_contOn κ α β).abs)).add
          ((hdG₀_cont κ α β).continuousOn.abs)
      · refine continuousOn_sum_fin4 fun κ => continuousOn_sum_fin4 fun η' =>
          continuousOn_sum_fin4 fun α => continuousOn_sum_fin4 fun β =>
            (hddG₀_cont κ η' α β).continuousOn.abs
    obtain ⟨M_raw, hM_raw⟩ := hKU_compact.exists_bound_of_continuousOn (hbig_contOn.mono hKU_sub_U)
    let M : ℝ := max 1 M_raw
    have hM_ge1 : 1 ≤ M := le_max_left 1 M_raw
    have hbig_le_M : ∀ r ∈ V_U, bigMod r ≤ M := by
      intro r hr
      have h1 := hM_raw r (hVU_sub_KU hr)
      rw [Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans (le_max_right 1 M_raw))
    have hbd_M : ∀ r ∈ V_U,
        (∀ α β : Fin 4, |G r α β| ≤ M ∧ |(G r)⁻¹ α β| ≤ M ∧
          |G₀ r α β| ≤ M ∧ |(G₀ r)⁻¹ α β| ≤ M) ∧
        (∀ κ α β : Fin 4, |pderivE4 κ (fun s => G s α β) r| ≤ M ∧
          |pderivE4 κ (fun s => (G s)⁻¹ α β) r| ≤ M ∧
          |pderivE4 κ (fun s => G₀ s α β) r| ≤ M) ∧
        (∀ κ η' α β : Fin 4, |pderivE4 κ (pderivE4 η' (fun s => G₀ s α β)) r| ≤ M) := by
      intro r hr
      have htot := hbig_le_M r hr
      have hnn1 : ∀ α β : Fin 4,
          0 ≤ |G r α β| + |(G r)⁻¹ α β| + |G₀ r α β| + |(G₀ r)⁻¹ α β| := fun _ _ => by positivity
      have hnn2 : ∀ κ α β : Fin 4,
          0 ≤ |pderivE4 κ (fun s => G s α β) r| + |pderivE4 κ (fun s => (G s)⁻¹ α β) r| +
            |pderivE4 κ (fun s => G₀ s α β) r| := fun _ _ _ => by positivity
      have hnn3 : ∀ κ η' α β : Fin 4,
          0 ≤ |pderivE4 κ (pderivE4 η' (fun s => G₀ s α β)) r| := fun _ _ _ _ => abs_nonneg _
      have hs1_nn : 0 ≤ ∑ α : Fin 4, ∑ β : Fin 4,
          (|G r α β| + |(G r)⁻¹ α β| + |G₀ r α β| + |(G₀ r)⁻¹ α β|) :=
        Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hnn1 α β
      have hs2_nn : 0 ≤ ∑ κ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          (|pderivE4 κ (fun s => G s α β) r| + |pderivE4 κ (fun s => (G s)⁻¹ α β) r| +
            |pderivE4 κ (fun s => G₀ s α β) r|) :=
        Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hnn2 κ α β
      have hs3_nn : 0 ≤ ∑ κ : Fin 4, ∑ η' : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          |pderivE4 κ (pderivE4 η' (fun s => G₀ s α β)) r| :=
        Finset.sum_nonneg fun κ _ => Finset.sum_nonneg fun η' _ =>
          Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => hnn3 κ η' α β
      refine ⟨fun α β => ?_, fun κ α β => ?_, fun κ η' α β => ?_⟩
      · have h_el : |G r α β| + |(G r)⁻¹ α β| + |G₀ r α β| + |(G₀ r)⁻¹ α β| ≤ M := by
          have ha : |G r α β| + |(G r)⁻¹ α β| + |G₀ r α β| + |(G₀ r)⁻¹ α β| ≤
              ∑ b : Fin 4, (|G r α b| + |(G r)⁻¹ α b| + |G₀ r α b| + |(G₀ r)⁻¹ α b|) :=
            Finset.single_le_sum (fun b _ => hnn1 α b) (Finset.mem_univ β)
          have hb : (∑ b : Fin 4, (|G r α b| + |(G r)⁻¹ α b| + |G₀ r α b| + |(G₀ r)⁻¹ α b|)) ≤
              ∑ a : Fin 4, ∑ b : Fin 4, (|G r a b| + |(G r)⁻¹ a b| + |G₀ r a b| + |(G₀ r)⁻¹ a b|) :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn1 a b) (Finset.mem_univ α)
          dsimp only [bigMod] at htot; linarith
        refine ⟨by linarith [abs_nonneg ((G r)⁻¹ α β), abs_nonneg (G₀ r α β), abs_nonneg ((G₀ r)⁻¹ α β)],
                by linarith [abs_nonneg (G r α β), abs_nonneg (G₀ r α β), abs_nonneg ((G₀ r)⁻¹ α β)],
                by linarith [abs_nonneg (G r α β), abs_nonneg ((G r)⁻¹ α β), abs_nonneg ((G₀ r)⁻¹ α β)],
                by linarith [abs_nonneg (G r α β), abs_nonneg ((G r)⁻¹ α β), abs_nonneg (G₀ r α β)]⟩
      · have h_el : |pderivE4 κ (fun s => G s α β) r| + |pderivE4 κ (fun s => (G s)⁻¹ α β) r| +
            |pderivE4 κ (fun s => G₀ s α β) r| ≤ M := by
          have ha : |pderivE4 κ (fun s => G s α β) r| + |pderivE4 κ (fun s => (G s)⁻¹ α β) r| +
              |pderivE4 κ (fun s => G₀ s α β) r| ≤
              ∑ b : Fin 4, (|pderivE4 κ (fun s => G s α b) r| +
                |pderivE4 κ (fun s => (G s)⁻¹ α b) r| + |pderivE4 κ (fun s => G₀ s α b) r|) :=
            Finset.single_le_sum (fun b _ => hnn2 κ α b) (Finset.mem_univ β)
          have hb : (∑ b : Fin 4, (|pderivE4 κ (fun s => G s α b) r| +
              |pderivE4 κ (fun s => (G s)⁻¹ α b) r| + |pderivE4 κ (fun s => G₀ s α b) r|)) ≤
              ∑ a : Fin 4, ∑ b : Fin 4, (|pderivE4 κ (fun s => G s a b) r| +
                |pderivE4 κ (fun s => (G s)⁻¹ a b) r| + |pderivE4 κ (fun s => G₀ s a b) r|) :=
            Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn2 κ a b) (Finset.mem_univ α)
          have hc' : (∑ a : Fin 4, ∑ b : Fin 4, (|pderivE4 κ (fun s => G s a b) r| +
              |pderivE4 κ (fun s => (G s)⁻¹ a b) r| + |pderivE4 κ (fun s => G₀ s a b) r|)) ≤
              ∑ k : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, (|pderivE4 k (fun s => G s a b) r| +
                |pderivE4 k (fun s => (G s)⁻¹ a b) r| + |pderivE4 k (fun s => G₀ s a b) r|) :=
            Finset.single_le_sum
              (fun k _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn2 k a b)
              (Finset.mem_univ κ)
          dsimp only [bigMod] at htot; linarith
        refine ⟨by linarith [abs_nonneg (pderivE4 κ (fun s => (G s)⁻¹ α β) r),
                             abs_nonneg (pderivE4 κ (fun s => G₀ s α β) r)],
                by linarith [abs_nonneg (pderivE4 κ (fun s => G s α β) r),
                             abs_nonneg (pderivE4 κ (fun s => G₀ s α β) r)],
                by linarith [abs_nonneg (pderivE4 κ (fun s => G s α β) r),
                             abs_nonneg (pderivE4 κ (fun s => (G s)⁻¹ α β) r)]⟩
      · have ha : |pderivE4 κ (pderivE4 η' (fun s => G₀ s α β)) r| ≤
            ∑ b : Fin 4, |pderivE4 κ (pderivE4 η' (fun s => G₀ s α b)) r| :=
          Finset.single_le_sum (fun b _ => hnn3 κ η' α b) (Finset.mem_univ β)
        have hb : (∑ b : Fin 4, |pderivE4 κ (pderivE4 η' (fun s => G₀ s α b)) r|) ≤
            ∑ a : Fin 4, ∑ b : Fin 4, |pderivE4 κ (pderivE4 η' (fun s => G₀ s a b)) r| :=
          Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn3 κ η' a b) (Finset.mem_univ α)
        have hc' : (∑ a : Fin 4, ∑ b : Fin 4, |pderivE4 κ (pderivE4 η' (fun s => G₀ s a b)) r|) ≤
            ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, |pderivE4 κ (pderivE4 e (fun s => G₀ s a b)) r| :=
          Finset.single_le_sum
            (fun e _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn3 κ e a b)
            (Finset.mem_univ η')
        have hd' : (∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, |pderivE4 κ (pderivE4 e (fun s => G₀ s a b)) r|) ≤
            ∑ k : Fin 4, ∑ e : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              |pderivE4 k (pderivE4 e (fun s => G₀ s a b)) r| :=
          Finset.single_le_sum
            (fun k _ => Finset.sum_nonneg fun e _ =>
              Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn3 k e a b)
            (Finset.mem_univ κ)
        dsimp only [bigMod] at htot; linarith
    obtain ⟨hm₀_pos, hεB_pos, hcoerc_cone⟩ :=
      waveEnergy_coercive_and_cone_flux_nonneg hc hr₀ hT_nn hη_pos
    let m₀ : ℝ := min 1 ((c ^ 2)⁻¹ * Real.exp (-2 * T_star / r₀))
    let μ_cone : ℝ := min η (η ^ 2 / (1 + η)) * m₀
    let ε_B : ℝ := min (m₀ / 6) (μ_cone / (2 * (16 + 4 * η)))
    let V_good : Set SpacetimePt4 :=
      {r ∈ V_U | ∀ α β : Fin 4, |(G r)⁻¹ α β - (G₀ r)⁻¹ α β| < ε_B}
    have hV_good_open : IsOpen V_good := by
      rw [isOpen_iff_mem_nhds]
      intro r hr
      have hrU : r ∈ U := hKU_sub_U (hVU_sub_KU hr.1)
      have hev_all : ∀ᶠ s in 𝓝 r, ∀ α β : Fin 4, |(G s)⁻¹ α β - (G₀ s)⁻¹ α β| < ε_B := by
        rw [Filter.eventually_all]
        intro α
        rw [Filter.eventually_all]
        intro β
        have hcAt : ContinuousAt (fun s => |(G s)⁻¹ α β - (G₀ s)⁻¹ α β|) r :=
          (((hB_cd1_at r hrU α β).continuousAt).sub (hB₀_cont α β).continuousAt).abs
        exact hcAt.eventually (isOpen_Iio.mem_nhds (hr.2 α β))
      filter_upwards [hVU_open.mem_nhds hr.1, hev_all] with s hsV hsB
      exact ⟨hsV, hsB⟩
    have hV_good_sub_U : V_good ⊆ U := fun _ hr => hKU_sub_U (hVU_sub_KU hr.1)
    let S_good : Set ℝ := {τ ∈ Icc 0 T_star | ∀ q ∈ K_compact, q 0 ≤ τ → G q = G₀ q}
    have h0_mem_S : (0 : ℝ) ∈ S_good := by
      refine ⟨⟨le_rfl, hT_nn⟩, fun q hq hq0 => ?_⟩
      have hq_zero : q 0 = 0 := le_antisymm hq0 hq.1.1
      have hx_Ω : spatialPart4 q ∈ Ω := by
        have hsp := (conePhi_nonneg_subset_DoD hr₀ hT_nn hq_star.2 hq.1.1 hq.1.2 hq.2).2
        simpa [Ω, Metric.mem_ball, dist_zero_right] using hsp
      have hq_mk : mkSpacetimePt4 0 (spatialPart4 q) = q := by
        rw [← hq_zero]; exact eq_mkSpacetimePt4_self q
      rw [← hq_mk]; exact (hjet0 _ hx_Ω).1
    have hS_ne : S_good.Nonempty := ⟨0, h0_mem_S⟩
    have hS_bdd : BddAbove S_good := ⟨T_star, fun _ hτ => hτ.1.2⟩
    let τ_sup : ℝ := sSup S_good
    have hτ_sup_nn : 0 ≤ τ_sup := le_csSup hS_bdd h0_mem_S
    have hτ_sup_le : τ_sup ≤ T_star := csSup_le hS_ne fun _ hτ => hτ.1.2
    have hτ_sup_mem : τ_sup ∈ S_good := by
      refine ⟨⟨hτ_sup_nn, hτ_sup_le⟩, fun q hq hq_le => ?_⟩
      rcases lt_or_eq_of_le hq_le with hlt | heq
      · obtain ⟨τ, hτS, hq_lt_τ⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
        exact hτS.2 q hq (le_of_lt hq_lt_τ)
      · rcases eq_or_lt_of_le hτ_sup_nn with hsup0 | hsup_pos
        · exact h0_mem_S.2 q hq (by linarith)
        · ext μ ν
          have hseg_cont : Continuous (fun s : ℝ => mkSpacetimePt4 s (spatialPart4 q)) := by
            have hEq : (fun s : ℝ => mkSpacetimePt4 s (spatialPart4 q)) =
                fun s => mkSpacetimePt4 s
                  (mkVec3Coord (spatialPart4 q 0) (spatialPart4 q 1) (spatialPart4 q 2)) := by
              ext s γ; rw [eq_mkVec3Coord_self]
            rw [hEq]
            exact continuous_mkSpacetimeCoord.comp (Continuous.prodMk continuous_id
              (Continuous.prodMk continuous_const
                (Continuous.prodMk continuous_const continuous_const)))
          have hqU : q ∈ U := hK_sub_U hq
          have hq_mk : mkSpacetimePt4 τ_sup (spatialPart4 q) = q := by
            rw [← heq]; exact eq_mkSpacetimePt4_self q
          have htend_G : Filter.Tendsto
              (fun s : ℝ => G (mkSpacetimePt4 s (spatialPart4 q)) μ ν)
              (nhdsWithin τ_sup (Iio τ_sup)) (𝓝 (G q μ ν)) := by
            have hcAt : ContinuousAt (fun r => G r μ ν) (mkSpacetimePt4 τ_sup (spatialPart4 q)) := by
              rw [hq_mk]; exact (hG_cd1 μ ν).continuousOn.continuousAt (hU.mem_nhds hqU)
            have hc_comp := ContinuousAt.comp (g := fun r => G r μ ν)
              (f := fun s : ℝ => mkSpacetimePt4 s (spatialPart4 q)) hcAt hseg_cont.continuousAt
            have ht1 := hc_comp.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio τ_sup))
            dsimp only [Function.comp_def] at ht1
            rwa [hq_mk] at ht1
          have htend_G₀ : Filter.Tendsto
              (fun s : ℝ => G₀ (mkSpacetimePt4 s (spatialPart4 q)) μ ν)
              (nhdsWithin τ_sup (Iio τ_sup)) (𝓝 (G₀ q μ ν)) := by
            have hc_comp : Continuous (fun s : ℝ => G₀ (mkSpacetimePt4 s (spatialPart4 q)) μ ν) :=
              (hG₀_cd 0 μ ν).continuous.comp hseg_cont
            have h1 := hc_comp.continuousAt (x := τ_sup).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Iio τ_sup))
            rwa [hq_mk] at h1
          have hev_eq : (fun s : ℝ => G (mkSpacetimePt4 s (spatialPart4 q)) μ ν) =ᶠ[nhdsWithin τ_sup (Iio τ_sup)]
              fun s : ℝ => G₀ (mkSpacetimePt4 s (spatialPart4 q)) μ ν := by
            filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hsup_pos)] with s hs_lt hs_pos
            have hs_lt' : s < τ_sup := hs_lt
            have hs_pos' : 0 < s := hs_pos
            have hs_Icc : s ∈ Icc 0 T_star := ⟨le_of_lt hs_pos', (le_of_lt hs_lt').trans hτ_sup_le⟩
            have hΦ_s : 0 ≤ Φ (mkSpacetimePt4 s (spatialPart4 q)) := by
              have hmono := conePhi_mono_time hr₀ hT_nn (le_of_lt hslack_pos) x_star
                (show s ≤ q 0 by linarith) (spatialPart4 q)
              rw [eq_mkSpacetimePt4_self q] at hmono
              exact hq.2.trans hmono
            have hqs_K : mkSpacetimePt4 s (spatialPart4 q) ∈ K_compact :=
              ⟨by simpa using hs_Icc, hΦ_s⟩
            obtain ⟨τ, hτS, hs_lt_τ⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hs_lt'
            exact congr_fun (congr_fun (hτS.2 _ hqs_K (by simp [le_of_lt hs_lt_τ])) μ) ν
          have : (nhdsWithin τ_sup (Iio τ_sup)).NeBot := inferInstance
          exact tendsto_nhds_unique (htend_G.congr' hev_eq) htend_G₀
    have hτ_eq_T : τ_sup = T_star := by
      by_contra hne_T
      have hτ_lt_T : τ_sup < T_star := lt_of_le_of_ne hτ_sup_le hne_T
      have hle_in_Vgood : ∀ q ∈ K_compact, q 0 ≤ τ_sup → q ∈ V_good := by
        intro q hq hq_le
        refine ⟨hF_cov hq, fun α β => ?_⟩
        rw [hτ_sup_mem.2 q hq hq_le, sub_self, abs_zero]
        exact hεB_pos
      let K_bad : Set SpacetimePt4 := K_compact \ V_good
      have hK_bad_compact : IsCompact K_bad := hK_compact.diff hV_good_open
      obtain ⟨τ₁, hτ_lt_τ₁, hτ₁_le_T, hcov_τ₁⟩ :
          ∃ τ₁ : ℝ, τ_sup < τ₁ ∧ τ₁ ≤ T_star ∧
            (∀ q : SpacetimePt4, q 0 ∈ Icc 0 τ₁ → 0 ≤ Φ q → q ∈ V_good) := by
        by_cases hbad_ne : K_bad.Nonempty
        · obtain ⟨q_min, hq_min_mem, hq_min_le⟩ :=
            hK_bad_compact.exists_isMinOn hbad_ne (coordCLM4 0).continuous.continuousOn
          have hq_min_gt : τ_sup < q_min 0 := by
            by_contra hle; push Not at hle
            exact hq_min_mem.2 (hle_in_Vgood q_min hq_min_mem.1 hle)
          let τ₁ := min T_star ((τ_sup + q_min 0) / 2)
          refine ⟨τ₁, lt_min hτ_lt_T (by linarith), min_le_left _ _, fun q hq0 hΦq => ?_⟩
          have hqK : q ∈ K_compact := ⟨⟨hq0.1, hq0.2.trans (min_le_left _ _)⟩, hΦq⟩
          by_contra hnotV
          have hle_q := hq_min_le (show q ∈ K_bad from ⟨hqK, hnotV⟩)
          change q_min 0 ≤ q 0 at hle_q
          have hq_le_mid : q 0 ≤ (τ_sup + q_min 0) / 2 := hq0.2.trans (min_le_right _ _)
          linarith
        · rw [Set.not_nonempty_iff_eq_empty] at hbad_ne
          refine ⟨T_star, hτ_lt_T, le_rfl, fun q hq0 hΦq => ?_⟩
          have hqK : q ∈ K_compact := ⟨hq0, hΦq⟩
          by_contra hnotV
          have : q ∈ K_bad := ⟨hqK, hnotV⟩
          rw [hbad_ne] at this; exact this
      have hτ₁_pos : 0 < τ₁ := lt_of_le_of_lt hτ_sup_nn hτ_lt_τ₁
      have hstep := wave_cone_gronwall_step hU hV_good_open hV_good_sub_U
        hc hr₀ hT_nn hτ₁_pos hτ₁_le_T hM_ge1 hm₀_pos hq_star.2
        hG_vac hG_cd2 hG_harm hΩ_sub hjet0 hcov_τ₁
        (fun r hr α β => le_of_lt (hr.2 α β))
        (fun r hr => hbd_M r hr.1) hcoerc_cone
      have hτ₁_mem_S : τ₁ ∈ S_good :=
        ⟨⟨le_of_lt hτ₁_pos, hτ₁_le_T⟩, fun q hq hq_le => hstep q ⟨hq.1.1, hq_le⟩ hq.2⟩
      have hτ₁_le_sup : τ₁ ≤ τ_sup := le_csSup hS_bdd hτ₁_mem_S
      linarith
    have hq_star_K : q_star ∈ K_compact :=
      ⟨⟨hT_nn, le_rfl⟩, le_of_lt (conePhi_apex_pos hslack_pos rfl rfl)⟩
    exact hτ_sup_mem.2 q_star hq_star_K (by rw [hτ_eq_T])

/-! #### 4E. Local 2-jet invariance of Kretschmann scalar and trapped-surface transfer to wave developments -/

lemma kretschmann4_eq_of_eventuallyEq {G₁ G₂ : Sym2Field4} {p : SpacetimePt4}
    (h : G₁ =ᶠ[𝓝 p] G₂) :
    kretschmann4 G₁ p = kretschmann4 G₂ p := by
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := _root_.eventually_nhds_iff.mp h
  have hch : ∀ q ∈ V, ∀ ρ α β : Fin 4,
      christoffel4 G₁ q ρ α β = christoffel4 G₂ q ρ α β := by
    intro q hq ρ α β
    have hpd : ∀ γ μ ν : Fin 4,
        pderivE4 γ (fun r => G₁ r μ ν) q = pderivE4 γ (fun r => G₂ r μ ν) q := by
      intro γ μ ν
      refine pderivE4_eq_of_eventuallyEq ?_ γ
      filter_upwards [hV_open.mem_nhds hq] with r hr
      exact congr_fun (congr_fun (hV_sub r hr) μ) ν
    unfold christoffel4
    rw [hV_sub q hq]
    simp_rw [hpd]
  have hriem : ∀ ρ σ α β : Fin 4, riemann4 G₁ p ρ σ α β = riemann4 G₂ p ρ σ α β := by
    intro ρ σ α β
    have hdch : ∀ γ μ ν : Fin 4,
        pderivE4 γ (fun q => christoffel4 G₁ q ρ μ ν) p =
          pderivE4 γ (fun q => christoffel4 G₂ q ρ μ ν) p := by
      intro γ μ ν
      refine pderivE4_eq_of_eventuallyEq ?_ γ
      filter_upwards [hV_open.mem_nhds hpV] with q hq
      exact hch q hq ρ μ ν
    unfold riemann4
    rw [hdch α β σ, hdch β α σ]
    simp_rw [hch p hpV]
  have hrlow : ∀ τ σ α β : Fin 4,
      riemannLower4 G₁ p τ σ α β = riemannLower4 G₂ p τ σ α β := by
    intro τ σ α β
    unfold riemannLower4
    rw [hV_sub p hpV]
    simp_rw [hriem]
  unfold kretschmann4
  rw [hV_sub p hpV]
  simp_rw [hrlow]

/-- Closed-form 4D Kretschmann curvature scalar of `kasnerWaveMetric4 c r₀`:
`kretschmann4 (kasnerWaveMetric4 c r₀) q = 192 * exp(12 * q 0 / r₀) / (c⁴ r₀⁴)` everywhere on
`ℝ^{1+3}`. -/
theorem kretschmann4_kasnerWaveMetric4 {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    (q : SpacetimePt4) :
    kretschmann4 (kasnerWaveMetric4 c r₀) q =
      192 * Real.exp (12 * (q 0) / r₀) / (c ^ 4 * r₀ ^ 4) := by
  let G₀ := kasnerWaveMetric4 c r₀
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hriem_eq : ∀ τ σ α β : Fin 4,
      riemann4 G₀ q τ σ α β =
        (if α = 0 ∧ τ = 0 ∧ β = σ ∧ β ≠ 0 then
          (kasnerWaveExpCoeff β * (6 + kasnerWaveExpCoeff β) / (2 * r₀ ^ 2)) *
            Real.exp ((6 + kasnerWaveExpCoeff β) * (q 0) / r₀) else 0) -
        (if β = 0 ∧ τ = 0 ∧ α = σ ∧ α ≠ 0 then
          (kasnerWaveExpCoeff α * (6 + kasnerWaveExpCoeff α) / (2 * r₀ ^ 2)) *
            Real.exp ((6 + kasnerWaveExpCoeff α) * (q 0) / r₀) else 0) +
        ∑ μ : Fin 4,
          (kasnerWaveChrisFormula r₀ (q 0) τ α μ * kasnerWaveChrisFormula r₀ (q 0) μ β σ -
           kasnerWaveChrisFormula r₀ (q 0) τ β μ * kasnerWaveChrisFormula r₀ (q 0) μ α σ) := by
    intro τ σ α β
    unfold riemann4
    have hch_fn : ∀ (μ γ δ : Fin 4),
        (fun r => christoffel4 G₀ r μ γ δ) =
          fun r => kasnerWaveChrisFormula r₀ (r 0) μ γ δ := by
      intro μ γ δ; ext r; exact christoffel4_kasnerWaveMetric4 hc hr₀ r μ γ δ
    have hch_pt : ∀ (μ γ δ : Fin 4),
        christoffel4 G₀ q μ γ δ = kasnerWaveChrisFormula r₀ (q 0) μ γ δ :=
      christoffel4_kasnerWaveMetric4 hc hr₀ q
    simp_rw [hch_fn, pderivE4_kasnerWaveChris r₀ hr₀, hch_pt]
  have hrlow_eq : ∀ τ σ α β : Fin 4,
      riemannLower4 G₀ q τ σ α β =
        (c ^ 2 * kasnerWaveSign τ * Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀)) *
          riemann4 G₀ q τ σ α β := by
    intro τ σ α β
    unfold riemannLower4
    rw [Finset.sum_eq_single τ]
    · simp [G₀, kasnerWaveMetric4]
    · intro ρ _ hρ; dsimp only [G₀, kasnerWaveMetric4]; rw [Matrix.diagonal_apply_ne _ (Ne.symm hρ), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ τ))
  have hcollapse : kretschmann4 G₀ q =
      ∑ τ : Fin 4, ∑ σ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        (c ^ 2 * kasnerWaveSign τ * Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀)) *
        ((c ^ 2)⁻¹ * kasnerWaveSign σ * Real.exp (-(kasnerWaveExpCoeff σ * (q 0) / r₀))) *
        ((c ^ 2)⁻¹ * kasnerWaveSign α * Real.exp (-(kasnerWaveExpCoeff α * (q 0) / r₀))) *
        ((c ^ 2)⁻¹ * kasnerWaveSign β * Real.exp (-(kasnerWaveExpCoeff β * (q 0) / r₀))) *
        (riemann4 G₀ q τ σ α β) ^ 2 := by
    unfold kretschmann4
    rw [inv_kasnerWaveMetric4 hc q]
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [Matrix.diagonal_apply]
    rw [Finset.sum_eq_single τ]
    · rw [Finset.sum_eq_single σ]
      · rw [Finset.sum_eq_single α]
        · rw [Finset.sum_eq_single β]
          · simp only [↓reduceIte]
            rw [hrlow_eq τ σ α β]
            have hsign : kasnerWaveSign τ * kasnerWaveSign τ = 1 := by
              fin_cases τ <;> norm_num [kasnerWaveSign]
            have hexp : Real.exp (-(kasnerWaveExpCoeff τ * (q 0) / r₀)) *
                Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            calc ((c ^ 2)⁻¹ * kasnerWaveSign τ * Real.exp (-(kasnerWaveExpCoeff τ * (q 0) / r₀))) *
                  ((c ^ 2)⁻¹ * kasnerWaveSign σ * Real.exp (-(kasnerWaveExpCoeff σ * (q 0) / r₀))) *
                  ((c ^ 2)⁻¹ * kasnerWaveSign α * Real.exp (-(kasnerWaveExpCoeff α * (q 0) / r₀))) *
                  ((c ^ 2)⁻¹ * kasnerWaveSign β * Real.exp (-(kasnerWaveExpCoeff β * (q 0) / r₀))) *
                  ((c ^ 2 * kasnerWaveSign τ * Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀)) *
                    riemann4 G₀ q τ σ α β) *
                  ((c ^ 2 * kasnerWaveSign τ * Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀)) *
                    riemann4 G₀ q τ σ α β)
                = ((c ^ 2)⁻¹ * c ^ 2) * (kasnerWaveSign τ * kasnerWaveSign τ) *
                  (Real.exp (-(kasnerWaveExpCoeff τ * (q 0) / r₀)) *
                    Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀)) *
                  ((c ^ 2 * kasnerWaveSign τ * Real.exp (kasnerWaveExpCoeff τ * (q 0) / r₀)) *
                    ((c ^ 2)⁻¹ * kasnerWaveSign σ * Real.exp (-(kasnerWaveExpCoeff σ * (q 0) / r₀))) *
                    ((c ^ 2)⁻¹ * kasnerWaveSign α * Real.exp (-(kasnerWaveExpCoeff α * (q 0) / r₀))) *
                    ((c ^ 2)⁻¹ * kasnerWaveSign β * Real.exp (-(kasnerWaveExpCoeff β * (q 0) / r₀))) *
                    (riemann4 G₀ q τ σ α β) ^ 2) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hc2_ne, hsign, hexp]; ring
          · intro β' _ hβ'; simp [Ne.symm hβ']
          · intro h; exact False.elim (h (Finset.mem_univ β))
        · intro α' _ hα'; simp [Ne.symm hα']
        · intro h; exact False.elim (h (Finset.mem_univ α))
      · intro σ' _ hσ'; simp [Ne.symm hσ']
      · intro h; exact False.elim (h (Finset.mem_univ σ))
    · intro τ' _ hτ'; simp [Ne.symm hτ']
    · intro h; exact False.elim (h (Finset.mem_univ τ))
  change kretschmann4 G₀ q = _
  rw [hcollapse]
  simp_rw [hriem_eq]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ne_eq,
    and_false, false_and, and_true, true_and,
    or_self, or_false, false_or,
    not_true_eq_false, not_false_eq_true, ↓reduceIte,
    kasnerWaveChrisFormula, kasnerWaveSign, kasnerWaveExpCoeff,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub, sub_self]
  set E := Real.exp (q 0 / r₀)
  have hE_ne : E ≠ 0 := ne_of_gt (Real.exp_pos _)
  have he_pos : ∀ (n : ℕ), Real.exp ((n : ℝ) * q 0 / r₀) = E ^ n := fun n => by
    dsimp [E]; rw [← Real.exp_nat_mul]; congr 1; ring
  have he_neg : ∀ (n : ℕ), Real.exp (-((n : ℝ) * q 0 / r₀)) = (E ^ n)⁻¹ := fun n => by
    rw [Real.exp_neg, he_pos]
  have he2 : Real.exp (2 * q 0 / r₀) = E ^ 2 := by simpa using he_pos 2
  have he62 : Real.exp ((6 + 2) * q 0 / r₀) = E ^ 8 := by
    rw [show ((6 : ℝ) + 2) = (8 : ℕ) by norm_num]; exact he_pos 8
  have he6m4 : Real.exp ((6 + -4) * q 0 / r₀) = E ^ 2 := by
    rw [show ((6 : ℝ) + -4) = (2 : ℕ) by norm_num]; exact he_pos 2
  have he12 : Real.exp (12 * q 0 / r₀) = E ^ 12 := by simpa using he_pos 12
  have hen2 : Real.exp (-(2 * q 0 / r₀)) = (E ^ 2)⁻¹ := by simpa using he_neg 2
  have hm4 : Real.exp (-4 * q 0 / r₀) = (E ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) * q 0 / r₀ = -(((4 : ℕ) : ℝ) * q 0 / r₀) by push_cast; ring]
    exact he_neg 4
  have hm6 : Real.exp (-6 * q 0 / r₀) = (E ^ 6)⁻¹ := by
    rw [show (-6 : ℝ) * q 0 / r₀ = -(((6 : ℕ) : ℝ) * q 0 / r₀) by push_cast; ring]
    exact he_neg 6
  have hnm4 : Real.exp (-(-4 * q 0 / r₀)) = E ^ 4 := by
    rw [show -((-4 : ℝ) * q 0 / r₀) = ((4 : ℕ) : ℝ) * q 0 / r₀ by push_cast; ring]
    exact he_pos 4
  have hnm6 : Real.exp (-(-6 * q 0 / r₀)) = E ^ 6 := by
    rw [show -((-6 : ℝ) * q 0 / r₀) = ((6 : ℕ) : ℝ) * q 0 / r₀ by push_cast; ring]
    exact he_pos 6
  rw [he12]
  simp only [hnm4, hnm6, hm4, hm6, hen2, he62, he6m4, he2]
  norm_num
  field_simp [hc_ne, hr_ne, hE_ne]
  ring

/-- Constant-wave-time slice induction for `kasnerWaveMetric4 c r₀` at `τ = kasnerWaveTimeOfSync r₀ t`
(`t < r₀ / 3`): with lapse `N_t = c * exp(-3 τ / r₀) = c * (1 - 3 t / r₀) > 0`, the time-shifted
wave metric `p ↦ kasnerWaveMetric4 c r₀ (mkSpacetimePt4 (τ + p 0) (spatialPart4 p))` induces
`(kasnerSliceMetric3 c (r₀ / 3) t, kasnerSliceSecondFund3 c (r₀ / 3) t)` on `ℝ³`. -/
lemma inducesSliceData3_kasnerWaveMetric4 {c r₀ t : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (ht : t < r₀ / 3) :
    let τ := kasnerWaveTimeOfSync r₀ t
    InducesSynchronousData3
      (fun p => kasnerWaveMetric4 c r₀ (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)))
      (c * Real.exp (-(3 * τ / r₀)))
      (kasnerSliceMetric3 c (r₀ / 3) t)
      (kasnerSliceSecondFund3 c (r₀ / 3) t) Set.univ := by
  intro τ
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have ht_eq : kasnerTimeOfWave r₀ τ = t := by
    have hinv := kasnerOfWavePt4_right_inv hr₀ (p := mkSpacetimePt4 t 0) (by simpa using ht)
    exact congrArg (fun p : SpacetimePt4 => p 0) hinv
  have hscale : kasnerScale (r₀ / 3) t = Real.exp (-(τ / r₀)) := by
    rw [← ht_eq]; exact kasnerScale_kasnerTimeOfWave hr₀ τ
  refine
    { c_pos := mul_pos hc (Real.exp_pos _)
      lapse_eq := fun x _ => ?_
      shift_eq := fun x _ i => ?_
      metric_eq := fun x _ i j => ?_
      secondFund_eq := fun x _ i j => ?_ }
  · simp only [kasnerWaveMetric4, Matrix.diagonal_apply_eq, mkSpacetimePt4_zero, add_zero,
      kasnerWaveSign, kasnerWaveExpCoeff]
    have hexp : Real.exp (-6 * τ / r₀) = (Real.exp (-(3 * τ / r₀))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  · refine ⟨?_, ?_⟩ <;> simp [kasnerWaveMetric4]
  · by_cases hij : i = j
    · subst hij
      have hidx : (⟨i.val + 1, by omega⟩ : Fin 4) = i.succ := rfl
      rw [hidx]
      simp only [kasnerWaveMetric4, kasnerSliceMetric3, Matrix.diagonal_apply_eq,
        mkSpacetimePt4_zero, add_zero, hscale]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.succ_zero_eq_one,
          kasnerWaveSign, kasnerWaveExpCoeff, mul_one]
        have he : Real.exp (-4 * τ / r₀) = (Real.exp (-(τ / r₀))) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [he]
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.succ_one_eq_two,
          kasnerWaveSign, kasnerWaveExpCoeff, mul_one]
        have he : Real.exp (-4 * τ / r₀) = (Real.exp (-(τ / r₀))) ^ 4 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [he]
      · have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, hs2,
          kasnerWaveSign, kasnerWaveExpCoeff, mul_one]
        have he : Real.exp (2 * τ / r₀) = ((Real.exp (-(τ / r₀))) ^ 2)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        rw [he]
    · have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ ⟨j.val + 1, by omega⟩ := by
        intro h; apply hij; ext; exact Nat.add_right_cancel (congrArg Fin.val h)
      simp [kasnerWaveMetric4, kasnerSliceMetric3, hij, hne]
  · by_cases hij : i = j
    · subst hij
      have hidx : (⟨i.val + 1, by omega⟩ : Fin 4) = i.succ := rfl
      rw [hidx]
      have hfn : (fun p : SpacetimePt4 =>
          kasnerWaveMetric4 c r₀ (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)) i.succ i.succ) =
          fun p => (c ^ 2 * Real.exp (kasnerWaveExpCoeff i.succ * τ / r₀)) *
            Real.exp ((kasnerWaveExpCoeff i.succ / r₀) * coordCLM4 0 p) := by
        ext p
        simp only [kasnerWaveMetric4, Matrix.diagonal_apply_eq, mkSpacetimePt4_zero]
        have hsign1 : kasnerWaveSign i.succ = 1 := by fin_cases i <;> rfl
        rw [hsign1, mul_one, mul_assoc, ← Real.exp_add]
        congr 2; dsimp only [coordCLM4_apply]; ring
      rw [hfn]
      have hd_in : HasFDerivAt
          (fun p : SpacetimePt4 => (kasnerWaveExpCoeff i.succ / r₀) * coordCLM4 0 p)
          ((kasnerWaveExpCoeff i.succ / r₀) • coordCLM4 0) (mkSpacetimePt4 0 x) :=
        (coordCLM4 0).hasFDerivAt.const_mul _
      have hd_exp : HasFDerivAt
          (fun p : SpacetimePt4 => (c ^ 2 * Real.exp (kasnerWaveExpCoeff i.succ * τ / r₀)) *
            Real.exp ((kasnerWaveExpCoeff i.succ / r₀) * coordCLM4 0 p))
          ((c ^ 2 * Real.exp (kasnerWaveExpCoeff i.succ * τ / r₀)) •
            (Real.exp ((kasnerWaveExpCoeff i.succ / r₀) * coordCLM4 0 (mkSpacetimePt4 0 x)) •
              ((kasnerWaveExpCoeff i.succ / r₀) • coordCLM4 0))) (mkSpacetimePt4 0 x) :=
        ((Real.hasDerivAt_exp _).comp_hasFDerivAt (mkSpacetimePt4 0 x) hd_in).const_mul
          (c ^ 2 * Real.exp (kasnerWaveExpCoeff i.succ * τ / r₀))
      unfold pderivE4
      rw [hd_exp.fderiv]
      simp only [_root_.smul_apply, coordCLM4_apply, basisE4_apply, mkSpacetimePt4_zero,
        mul_zero, Real.exp_zero, smul_eq_mul, kasnerSliceSecondFund3,
        Matrix.diagonal_apply_eq, hscale]
      have hE_ne : Real.exp (τ / r₀) ≠ 0 := ne_of_gt (Real.exp_pos _)
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.succ_zero_eq_one,
          kasnerWaveExpCoeff]
        have h1 : Real.exp (-(3 * τ / r₀)) = ((Real.exp (τ / r₀)) ^ 3)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        have h2 : Real.exp (-4 * τ / r₀) = ((Real.exp (τ / r₀)) ^ 4)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        have h3 : Real.exp (-(τ / r₀)) = (Real.exp (τ / r₀))⁻¹ := Real.exp_neg _
        rw [h1, h2, h3]; field_simp [hc_ne, hr_ne, hE_ne]; ring
      · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Fin.succ_one_eq_two,
          kasnerWaveExpCoeff]
        have h1 : Real.exp (-(3 * τ / r₀)) = ((Real.exp (τ / r₀)) ^ 3)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        have h2 : Real.exp (-4 * τ / r₀) = ((Real.exp (τ / r₀)) ^ 4)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        have h3 : Real.exp (-(τ / r₀)) = (Real.exp (τ / r₀))⁻¹ := Real.exp_neg _
        rw [h1, h2, h3]; field_simp [hc_ne, hr_ne, hE_ne]; ring
      · have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
        simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, hs2, kasnerWaveExpCoeff]
        have h1 : Real.exp (-(3 * τ / r₀)) = ((Real.exp (τ / r₀)) ^ 3)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        have h2 : Real.exp (2 * τ / r₀) = (Real.exp (τ / r₀)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h3 : Real.exp (-(τ / r₀)) = (Real.exp (τ / r₀))⁻¹ := Real.exp_neg _
        rw [h1, h2, h3]; field_simp [hc_ne, hr_ne, hE_ne]
    · have hne : (⟨i.val + 1, by omega⟩ : Fin 4) ≠ ⟨j.val + 1, by omega⟩ := by
        intro h; apply hij; ext; exact Nat.add_right_cancel (congrArg Fin.val h)
      have hfn : (fun p : SpacetimePt4 =>
          kasnerWaveMetric4 c r₀ (mkSpacetimePt4 (τ + p 0) (spatialPart4 p))
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) = fun _ => 0 := by
        ext p; simp [kasnerWaveMetric4, Matrix.diagonal_apply_ne _ hne]
      rw [hfn, pderivE4_const]
      simp [kasnerSliceSecondFund3, hij]

/-- **Isometric transfer of dynamical compact trapped `2`-ellipsoids and 4D Kretschmann blowup
to arbitrary `C²` wave-gauge Einstein vacuum developments of `(g₀, k₀)`**:
For ANY `C²` 4D Lorentzian Einstein vacuum metric `G` (`Ric^{(4)}(G) = 0`) on an open set
`U ⊆ ℝ^{1+3}` containing `kasnerWaveFutureDoD4 r₀` that satisfies the harmonic/wave coordinate
gauge `harmonicGaugeVec4 G = 0` on `U` and induces `(g₀, k₀)` synchronously on
`B(0, (126 / 125) r₀)` (where `(g₀, k₀)` coincides with `(flatScaledMetric3 c, kasnerCoreSecondFund3 c r₀)`
on `B(0, (126 / 125) r₀)`):
1. `G` agrees identically with `kasnerWaveMetric4 c r₀` throughout `kasnerWaveFutureDoD4 r₀`;
2. For every `δ ∈ (0, (1 / 125) r₀]`, there exists `t_δ ∈ (0, r₀ / 3)` such that for every
   `t ∈ [t_δ, r₀ / 3)` (`τ = kasnerWaveTimeOfSync r₀ t > 0`), the constant-wave-time slice `{τ} × B(0, δ)`
   of `G` induces `(kasnerSliceMetric3 c (r₀ / 3) t, kasnerSliceSecondFund3 c (r₀ / 3) t)` with
   lapse `c * exp(-3 τ / r₀)`, contains the smooth compact embedded trapped `2`-ellipsoid
   `kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt`, and exhibits the exact 4D Kretschmann curvature
   `kretschmann4 G (mkSpacetimePt4 τ x) = 64 / (27 c⁴ (r₀ / 3 - t)⁴) → +∞` as `t → (r₀ / 3)⁻` (`τ → +∞`). -/
theorem dynamical_trapped_surface_and_kretschmann_wave_development4
    {G : Sym2Field4} {U : Set SpacetimePt4} (hU : IsOpen U)
    {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀)
    {g₀ k₀ : Sym2Field3}
    (hg_core : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀), g₀ x = flatScaledMetric3 c x)
    (hk_core : ∀ x ∈ Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀), k₀ x = kasnerCoreSecondFund3 c r₀ x)
    (hG_vac : SatisfiesEinsteinVacuum4 G U)
    (hG_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun r => G r α β) U)
    (hG_harm : ∀ r ∈ U, ∀ ρ : Fin 4, harmonicGaugeVec4 G r ρ = 0)
    (hDoD_sub : kasnerWaveFutureDoD4 r₀ ⊆ U)
    (hind_G : InducesSynchronousData3 G c g₀ k₀
      (Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀))) :
    (∀ q ∈ kasnerWaveFutureDoD4 r₀, G q = kasnerWaveMetric4 c r₀ q) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ (1 / 125 : ℝ) * r₀ →
      ∃ t_δ : ℝ, 0 < t_δ ∧ t_δ < r₀ / 3 ∧
        ∀ (t : ℝ), t_δ ≤ t → ∀ (ht_lt : t < r₀ / 3),
          let τ := kasnerWaveTimeOfSync r₀ t
          0 < τ ∧
          InducesSynchronousData3
            (fun p => G (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)))
            (c * Real.exp (-(3 * τ / r₀)))
            (kasnerSliceMetric3 c (r₀ / 3) t)
            (kasnerSliceSecondFund3 c (r₀ / 3) t)
            (Metric.ball (0 : Vec3) δ) ∧
          IsTrappedSurface3
            (kasnerSliceMetric3 c (r₀ / 3) t)
            (kasnerSliceSecondFund3 c (r₀ / 3) t)
            (kasnerTrappedEllipsoid3 r₀ t hr₀ ht_lt)
            (Metric.ball (0 : Vec3) δ) ∧
          ∀ x ∈ Metric.ball (0 : Vec3) δ,
            mkSpacetimePt4 τ x ∈ kasnerWaveFutureDoD4 r₀ ∧
            kretschmann4 G (mkSpacetimePt4 τ x) =
              64 / (27 * c ^ 4 * (r₀ / 3 - t) ^ 4)) := by
  let Ω := Metric.ball (0 : Vec3) ((126 / 125 : ℝ) * r₀)
  have hΩ_sub : ∀ x ∈ Ω, mkSpacetimePt4 0 x ∈ U := by
    intro x hx
    apply hDoD_sub
    refine ⟨by simp, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    simpa using hx
  have hind_flat : InducesSynchronousData3 G c (flatScaledMetric3 c) (kasnerCoreSecondFund3 c r₀) Ω :=
    { c_pos := hc
      lapse_eq := hind_G.lapse_eq
      shift_eq := hind_G.shift_eq
      metric_eq := fun x hx i j => (hind_G.metric_eq x hx i j).trans (congr_fun (congr_fun (hg_core x hx) i) j)
      secondFund_eq := fun x hx i j => (hind_G.secondFund_eq x hx i j).trans (congr_fun (congr_fun (hk_core x hx) i) j) }
  have huniq : ∀ q ∈ kasnerWaveFutureDoD4 r₀, G q = kasnerWaveMetric4 c r₀ q := fun q hq =>
    einstein_vacuum_wave_gauge_uniqueness_kasnerDoD4 hU hc hr₀ hG_vac hG_cd2 hG_harm hΩ_sub hind_flat
      hq (fun r hr => hDoD_sub hr.1)
  refine ⟨huniq, fun {δ} hδ_pos hδ_le => ?_⟩
  have hδ_le_r₀ : δ ≤ r₀ := hδ_le.trans (by linarith)
  obtain ⟨_, t_δ, htδ_pos, htδ_lt, hemerge⟩ :=
    dynamical_trapped_surface_emergence_kasner4 hc hr₀ hδ_pos hδ_le_r₀
  refine ⟨t_δ, htδ_pos, htδ_lt, fun t ht_ge ht_lt => ?_⟩
  intro τ
  have ht_pos : 0 < t := lt_of_lt_of_le htδ_pos ht_ge
  have h1_sub_pos : 0 < 1 - 3 * t / r₀ := by
    rw [sub_pos, div_lt_one hr₀]; linarith
  have h1_sub_lt1 : 1 - 3 * t / r₀ < 1 := by
    have : 0 < 3 * t / r₀ := div_pos (by linarith) hr₀
    linarith
  have hτ_pos : 0 < τ := by
    dsimp [τ]; unfold kasnerWaveTimeOfSync
    have hlog_neg : Real.log (1 - 3 * t / r₀) < 0 := Real.log_neg h1_sub_pos h1_sub_lt1
    nlinarith
  let V_int : Set SpacetimePt4 :=
    {q : SpacetimePt4 | 0 < q 0 ∧
      ‖spatialPart4 q‖ + r₀ * (1 - Real.exp (-(q 0 / r₀))) < (126 / 125 : ℝ) * r₀}
  have hV_int_open : IsOpen V_int := by
    have hsp_cont : Continuous spatialPart4 := by
      have hEq : spatialPart4 = fun q : SpacetimePt4 =>
          q 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          q 2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          q 3 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext q i; fin_cases i <;> simp [spatialPart4]
      rw [hEq]
      exact (((coordCLM4 1).continuous.smul continuous_const).add
        ((coordCLM4 2).continuous.smul continuous_const)).add
        ((coordCLM4 3).continuous.smul continuous_const)
    exact (isOpen_Ioi.preimage (coordCLM4 0).continuous).inter
      (isOpen_lt (hsp_cont.norm.add (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (((coordCLM4 0).continuous.div_const r₀).neg))))) continuous_const)
  have hV_int_sub : V_int ⊆ kasnerWaveFutureDoD4 r₀ := fun q hq => ⟨le_of_lt hq.1, hq.2⟩
  have hpt_in_Vint : ∀ x ∈ Metric.ball (0 : Vec3) δ, mkSpacetimePt4 τ x ∈ V_int := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hx_lt : ‖x‖ < (1 / 125 : ℝ) * r₀ := lt_of_lt_of_le hx hδ_le
    have hexp_pos : 0 < Real.exp (-(τ / r₀)) := Real.exp_pos _
    have hrmul : r₀ * (1 - Real.exp (-(τ / r₀))) < r₀ := by nlinarith
    refine ⟨by simpa using hτ_pos, ?_⟩
    simp only [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
    linarith
  have hev_at : ∀ x ∈ Metric.ball (0 : Vec3) δ,
      G =ᶠ[𝓝 (mkSpacetimePt4 τ x)] kasnerWaveMetric4 c r₀ := by
    intro x hx
    filter_upwards [hV_int_open.mem_nhds (hpt_in_Vint x hx)] with q hq
    exact huniq q (hV_int_sub hq)
  have hind_K_slice := inducesSliceData3_kasnerWaveMetric4 (c := c) hc hr₀ ht_lt
  have hind_G_slice : InducesSynchronousData3
      (fun p => G (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)))
      (c * Real.exp (-(3 * τ / r₀)))
      (kasnerSliceMetric3 c (r₀ / 3) t)
      (kasnerSliceSecondFund3 c (r₀ / 3) t)
      (Metric.ball (0 : Vec3) δ) := by
    have hshift_cont : Continuous (fun p : SpacetimePt4 =>
        mkSpacetimePt4 (τ + p 0) (spatialPart4 p)) := by
      have hEq : (fun p : SpacetimePt4 => mkSpacetimePt4 (τ + p 0) (spatialPart4 p)) =
          fun p => p + τ • basisE4 0 := by
        ext p μ; fin_cases μ <;> simp [mkSpacetimePt4, spatialPart4, basisE4, add_comm]
      rw [hEq]; exact continuous_id.add continuous_const
    refine
      { c_pos := hind_K_slice.c_pos
        lapse_eq := fun x hx => ?_
        shift_eq := fun x hx i => ?_
        metric_eq := fun x hx i j => ?_
        secondFund_eq := fun x hx i j => ?_ }
    · simp only [mkSpacetimePt4_zero, add_zero, spatialPart4_mkSpacetimePt4]
      rw [huniq _ (hV_int_sub (hpt_in_Vint x hx))]
      simpa using hind_K_slice.lapse_eq x trivial
    · simp only [mkSpacetimePt4_zero, add_zero, spatialPart4_mkSpacetimePt4]
      rw [huniq _ (hV_int_sub (hpt_in_Vint x hx))]
      simpa using hind_K_slice.shift_eq x trivial i
    · simp only [mkSpacetimePt4_zero, add_zero, spatialPart4_mkSpacetimePt4]
      rw [huniq _ (hV_int_sub (hpt_in_Vint x hx))]
      simpa using hind_K_slice.metric_eq x trivial i j
    · have hev_shift : (fun p : SpacetimePt4 =>
          G (mkSpacetimePt4 (τ + p 0) (spatialPart4 p)) ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)
          =ᶠ[𝓝 (mkSpacetimePt4 0 x)]
          (fun p => kasnerWaveMetric4 c r₀ (mkSpacetimePt4 (τ + p 0) (spatialPart4 p))
            ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩) := by
        have hshift0 : mkSpacetimePt4 (τ + (mkSpacetimePt4 0 x) 0)
            (spatialPart4 (mkSpacetimePt4 0 x)) = mkSpacetimePt4 τ x := by simp
        have htend : Filter.Tendsto
            (fun p : SpacetimePt4 => mkSpacetimePt4 (τ + p 0) (spatialPart4 p))
            (𝓝 (mkSpacetimePt4 0 x)) (𝓝 (mkSpacetimePt4 τ x)) := by
          have h1 := hshift_cont.continuousAt (x := mkSpacetimePt4 0 x).tendsto
          rwa [hshift0] at h1
        filter_upwards [htend.eventually (hev_at x hx)] with p hp
        exact congr_fun (congr_fun hp _) _
      rw [pderivE4_eq_of_eventuallyEq hev_shift 0]
      exact hind_K_slice.secondFund_eq x trivial i j
  refine ⟨hτ_pos, hind_G_slice, (hemerge t ht_ge ht_lt).1, fun x hx => ⟨hV_int_sub (hpt_in_Vint x hx), ?_⟩⟩
  rw [kretschmann4_eq_of_eventuallyEq (hev_at x hx),
      kretschmann4_kasnerWaveMetric4 hc hr₀ (mkSpacetimePt4 τ x)]
  simp only [mkSpacetimePt4_zero]
  have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hTt_ne : r₀ / 3 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_lt)
  have hexp_neg3 : Real.exp (-(3 * τ / r₀)) = 1 - 3 * t / r₀ := by
    have h1 : -(3 * τ / r₀) = Real.log (1 - 3 * t / r₀) := by
      dsimp [τ]; unfold kasnerWaveTimeOfSync; field_simp [hr_ne]
    rw [h1, Real.exp_log h1_sub_pos]
  have hexp12 : Real.exp (12 * τ / r₀) = ((Real.exp (-(3 * τ / r₀))) ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [hexp12, hexp_neg3]
  have h1sub_eq : 1 - 3 * t / r₀ = 3 * (r₀ / 3 - t) / r₀ := by field_simp [hr_ne]
  rw [h1sub_eq]
  field_simp [hc_ne, hr_ne, hTt_ne]
  ring

end TruthMines.WeakCosmicCensorship
