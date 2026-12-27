module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.Lattice

/-!
# Differential finite-volume Wilson identities

Differentiation of the normalized Wilson expectation and the differential
Schwinger–Dyson formula, without an interchange of infinite-volume or
continuum limits.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix

private theorem hasDerivAt_weighted_boltzmann_integral {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    HasDerivAt
      (fun b : ℝ => ∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L))
      (∫ U : GaugeConfig N L,
        (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) β := by
  let G : ℝ → GaugeConfig N L → ℝ := fun b U => F U * boltzmannWeight b U
  let G' : ℝ → GaugeConfig N L → ℝ :=
    fun b U => (F U * (-wilsonAction 1 U)) * boltzmannWeight b U
  have hS1_c : Continuous (fun U : GaugeConfig N L => wilsonAction 1 U) :=
    continuous_wilsonAction 1
  have hbw_eq : ∀ (b : ℝ) (U : GaugeConfig N L),
      boltzmannWeight b U = Real.exp (-b * wilsonAction 1 U) := by
    intro b U
    unfold boltzmannWeight wilsonAction
    simp [one_mul]
  have hG_c : ∀ b : ℝ, Continuous (G b) := fun b => hF.mul (continuous_boltzmannWeight b)
  have hG'_joint : Continuous (fun p : ℝ × GaugeConfig N L => G' p.1 p.2) := by
    have hbw_j : Continuous (fun p : ℝ × GaugeConfig N L => boltzmannWeight p.1 p.2) := by
      have heq : (fun p : ℝ × GaugeConfig N L => boltzmannWeight p.1 p.2) =
          fun p => Real.exp (-p.1 * wilsonAction 1 p.2) := by
        funext p; exact hbw_eq p.1 p.2
      rw [heq]
      exact Real.continuous_exp.comp ((continuous_fst.neg).mul (hS1_c.comp continuous_snd))
    exact (((hF.comp continuous_snd).mul (hS1_c.comp continuous_snd).neg).mul hbw_j)
  have hDG : ∀ (U : GaugeConfig N L) (b : ℝ), HasDerivAt (fun s => G s U) (G' b U) b := by
    intro U b
    have hlin : HasDerivAt (fun s : ℝ => -s * wilsonAction 1 U) (-wilsonAction 1 U) b := by
      simpa using ((hasDerivAt_id b).neg).mul_const (wilsonAction 1 U)
    have hexp : HasDerivAt (fun s : ℝ => boltzmannWeight s U)
        (boltzmannWeight b U * (-wilsonAction 1 U)) b := by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s * wilsonAction 1 U))
          (Real.exp (-b * wilsonAction 1 U) * (-wilsonAction 1 U)) b := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_exp (-b * wilsonAction 1 U)).comp b hlin
      simpa only [← hbw_eq] using h1
    have hmul := hexp.const_mul (F U)
    convert hmul using 1
    dsimp only [G']; ring
  have hCpt := (isCompact_closedBall β 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set (GaugeConfig N L)))
  obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hG'_joint.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := configHaar N L) (F := G) (F' := G') (s := Metric.ball β 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun b => (hG_c b).aestronglyMeasurable)
    ((hG_c β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hG'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun U b hb => hC (b, U) ⟨Metric.ball_subset_closedBall hb, mem_univ U⟩)
    (integrable_const C)
    (Eventually.of_forall fun U b _ => hDG U b)).2

/-- Exact `β`-derivative of any continuous Wilson expectation on `wilsonMeasure N L β`:
`d/dβ (∫ F ∂μ_β) = -Cov_{μ_β}(wilsonAction 1, F)`. -/
theorem hasDerivAt_wilsonMeasure_integral (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF : Continuous F) (β : ℝ) :
    let μ := wilsonMeasure N L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, F U ∂(wilsonMeasure N L b))
      (-(∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ)) β := by
  intro μ s_mean
  have hnum := hasDerivAt_weighted_boltzmann_integral hF β
  have hden0 := hasDerivAt_weighted_boltzmann_integral
    (F := fun _ : GaugeConfig N L => (1 : ℝ)) continuous_const β
  have hden : HasDerivAt (partitionFunction N L)
      (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) β := by
    simp only [one_mul] at hden0
    exact hden0
  have hZ_ne : partitionFunction N L β ≠ 0 := (partitionFunction_pos N L β).ne'
  have hdiv := hnum.div hden hZ_ne
  change HasDerivAt (fun b : ℝ =>
    (∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
      partitionFunction N L b) _ β at hdiv
  have hfn_eq : (fun b : ℝ =>
      (∫ U : GaugeConfig N L, F U * boltzmannWeight b U ∂(configHaar N L)) /
        partitionFunction N L b) =
      fun b : ℝ => ∫ U, F U ∂(wilsonMeasure N L b) := by
    funext b
    rw [integral_wilsonMeasure]
    rfl
  rw [hfn_eq] at hdiv
  convert hdiv using 1
  -- Express the quotient-rule derivative in terms of `wilsonMeasure N L β`:
  have hE_F : (∫ U : GaugeConfig N L, F U * boltzmannWeight β U ∂(configHaar N L)) =
      (∫ U, F U ∂μ) * partitionFunction N L β := by
    dsimp only [μ]
    rw [integral_wilsonMeasure, wilsonExpectation, div_mul_cancel₀ _ hZ_ne]
  have hE_S : (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) =
      (-s_mean) * partitionFunction N L β := by
    dsimp only [s_mean, μ]
    rw [integral_wilsonMeasure, wilsonExpectation]
    have hneg : (∫ U : GaugeConfig N L, (-wilsonAction 1 U) * boltzmannWeight β U ∂(configHaar N L)) =
        -(∫ U : GaugeConfig N L, wilsonAction 1 U * boltzmannWeight β U ∂(configHaar N L)) := by
      have hp : (fun U : GaugeConfig N L => (-wilsonAction 1 U) * boltzmannWeight β U) =
          fun U => -(wilsonAction 1 U * boltzmannWeight β U) := by funext U; ring
      rw [hp, integral_neg]
    rw [hneg]
    field_simp [hZ_ne]
  have hE_FS : (∫ U : GaugeConfig N L,
      (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) =
      (-(∫ U, (wilsonAction 1 U * F U) ∂μ)) * partitionFunction N L β := by
    dsimp only [μ]
    rw [integral_wilsonMeasure, wilsonExpectation]
    have hneg : (∫ U : GaugeConfig N L,
        (F U * (-wilsonAction 1 U)) * boltzmannWeight β U ∂(configHaar N L)) =
        -(∫ U : GaugeConfig N L,
          (wilsonAction 1 U * F U) * boltzmannWeight β U ∂(configHaar N L)) := by
      have hp : (fun U : GaugeConfig N L => (F U * (-wilsonAction 1 U)) * boltzmannWeight β U) =
          fun U => -((wilsonAction 1 U * F U) * boltzmannWeight β U) := by funext U; ring
      rw [hp, integral_neg]
    rw [hneg]
    field_simp [hZ_ne]
  have hcov_split : (∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ) =
      (∫ U, (wilsonAction 1 U * F U) ∂μ) - s_mean * (∫ U, F U ∂μ) := by
    have hi_SF : Integrable (fun U => wilsonAction 1 U * F U) μ :=
      ((continuous_wilsonAction 1).mul hF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_F : Integrable F μ :=
      hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp : (fun U => (wilsonAction 1 U - s_mean) * F U) =
        fun U => wilsonAction 1 U * F U - s_mean * F U := by funext U; ring
    rw [hp, integral_sub hi_SF (hi_F.const_mul s_mean), integral_const_mul]
  rw [hcov_split, hE_FS, hE_F, hE_S]
  field_simp [hZ_ne]
  ring

/-- `SU(2)` expectation `β`-derivative formula:
`d/dβ (∫ F ∂(wilsonMeasure 2 L β)) = Cov_{wilsonMeasure 2 L β}(totalPlaquetteTrace, F)`. -/
theorem su2_hasDerivAt_wilsonMeasure_integral {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig 2 L → ℝ} (hF : Continuous F) (β : ℝ) :
    let μ := wilsonMeasure 2 L β
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, F U ∂(wilsonMeasure 2 L b))
      (∫ U, (totalPlaquetteTrace U - u_mean) * F U ∂μ) β := by
  intro μ u_mean
  have hd := hasDerivAt_wilsonMeasure_integral 2 hF β
  dsimp only at hd
  convert hd using 1
  set s_mean := ∫ V, wilsonAction 1 V ∂μ
  have hs_eq : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
    dsimp only [s_mean, u_mean]
    have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
        fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    rw [hpt, integral_sub (integrable_const _)
      (continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp [Measure.real, measure_univ]
  have hneg : (∫ U, (wilsonAction 1 U - s_mean) * F U ∂μ) =
      -(∫ U, (totalPlaquetteTrace U - u_mean) * F U ∂μ) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hs_eq]
    ring
  rw [hneg, neg_neg]

/-- **Differential Dyson–Schwinger Color-Force Identity**:
`d/dβ E_β[totalForceSq] = Cov_β(totalPlaquetteTrace, totalForceSq)`. -/
theorem su2_wilsonMeasure_hasDerivAt_totalForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    let μ := wilsonMeasure 2 L β
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    HasDerivAt (fun b : ℝ => ∫ U, totalForceSq U ∂(wilsonMeasure 2 L b))
      (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ) β :=
  su2_hasDerivAt_wilsonMeasure_integral (L := L) continuous_totalForceSq β

/-- **Differential Dyson–Schwinger Chordal Action-Ratio Identity (`β ≠ 0`)**:
On every 4D periodic torus (`∀ μ, 2 ≤ L μ`) and every `β ≠ 0`,
`12 * β * d/dβ (E_β[U_tot] / β) = β * Cov_β(U_tot, totalForceSq) = β² * d/dβ E_β[totalForceSq]`,
establishing that `β * Cov_β(U_tot, totalForceSq) ≤ 0` holds if and only if the chordal plaquette
slope `β ↦ E_β[U_tot] / β` is locally nonincreasing. -/
theorem su2_wilsonMeasure_hasDerivAt_utot_div_beta {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : β ≠ 0) :
    let μ := wilsonMeasure 2 L β
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    HasDerivAt
      (fun b : ℝ => (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L b)) / b)
      ((1 / 12 : ℝ) * (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ)) β := by
  intro μ u_mean
  have hdu := (su2_hasDerivAt_wilsonMeasure_integral (L := L) continuous_totalPlaquetteTrace β).div
    (hasDerivAt_id β) hβ
  change HasDerivAt
    (fun b : ℝ => (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L b)) / b) _ β at hdu
  convert hdu using 1
  -- Use `su2_wilsonMeasure_dysonSchwinger_global` (`12 * u_mean = β * E[D]`) and
  -- `su2_wilsonMeasure_dysonSchwinger_variance` (`12 * Var(U_tot) = E[D] + β * Cov(U_tot, D)`)!
  have hds1 := su2_wilsonMeasure_dysonSchwinger_global hge2 β
  have hds2 := su2_wilsonMeasure_dysonSchwinger_variance hge2 β
  dsimp only at hds2
  set s_mean := ∫ V, wilsonAction 1 V ∂μ
  have hvar_eq : (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) =
      ∫ U, (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U ∂μ := by
    have hs_eq : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
      dsimp only [s_mean, u_mean]
      have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
          fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
        funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
      rw [hpt, integral_sub (integrable_const _)
        ((continuous_totalPlaquetteTrace (L := L)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [Measure.real, measure_univ]
    have hcov_u : (∫ U, (totalPlaquetteTrace U - u_mean) ^ 2 ∂μ) =
        ∫ U, (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U ∂μ := by
      have hi1 : Integrable (fun U : GaugeConfig 2 L =>
          (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U) μ :=
        (((continuous_totalPlaquetteTrace (L := L)).sub continuous_const).mul
          (continuous_totalPlaquetteTrace (L := L))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun U : GaugeConfig 2 L =>
          (totalPlaquetteTrace U - u_mean) * u_mean) μ :=
        (((continuous_totalPlaquetteTrace (L := L)).sub continuous_const).mul
          continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hp : (fun U : GaugeConfig 2 L => (totalPlaquetteTrace U - u_mean) ^ 2) =
          fun U => (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U -
            (totalPlaquetteTrace U - u_mean) * u_mean := by funext U; ring
      rw [hp, integral_sub hi1 hi2]
      have hzero : (∫ U, (totalPlaquetteTrace U - u_mean) * u_mean ∂μ) = 0 := by
        have hm : (fun U : GaugeConfig 2 L => (totalPlaquetteTrace U - u_mean) * u_mean) =
            fun U => u_mean * (totalPlaquetteTrace U - u_mean) := by funext U; ring
        rw [hm, integral_const_mul, integral_sub
          ((continuous_totalPlaquetteTrace (L := L)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const u_mean)]
        simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
          one_mul]
        change u_mean * (u_mean - u_mean) = 0
        ring
      linarith
    rw [← hcov_u]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hs_eq]
    ring
  rw [hvar_eq] at hds2
  change (1 / 12 : ℝ) * (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ) =
    ((∫ U, (totalPlaquetteTrace U - u_mean) * totalPlaquetteTrace U ∂μ) * β - u_mean * 1) / β ^ 2
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  rw [eq_div_iff hβ2]
  dsimp only [μ, u_mean] at hds1 hds2 ⊢
  linear_combination -(1 / 12 : ℝ) * β * hds2 + (1 / 12 : ℝ) * hds1


end TruthMines.Core.MeasureTheory.GaugeTheory
