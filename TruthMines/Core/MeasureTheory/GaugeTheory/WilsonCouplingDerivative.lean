/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Coupling differentiation of the finite Wilson Gibbs measure

The exact finite-volume derivative of a Boltzmann-weighted integral and
of a normalized Wilson expectation, for every rank, period profile and
continuous real observable. The compact-group dominated-convergence
argument generalizes the former rank-three implementation. No exchange
with an infinite-volume or continuum limit is performed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset
open scoped Topology

/-- Differentiate a finite Wilson Boltzmann integral at a real coupling. -/
theorem hasDerivAt_weighted_boltzmann_integral {N : ℕ} {L : Fin 4 → ℕ}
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

end TruthMines.Core.MeasureTheory.GaugeTheory
