/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopySymPower.ArchimedeanBounds

/-! # Unit-split trace continuations and pole assembly

The hypotheses of the unit-split analytic continuation come from the
intrinsic Satake inverse and the full-modulus character sums. This file
connects the genuine Dirichlet series to their exact continuation and
then to the normalized Mellin limits.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.BeyondEndoscopySymPower

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology ComplexConjugate
noncomputable section

private theorem unitElliptic_divisorIntegral {κ : ℕ} (hκ : 2 ≤ κ) (n : ℕ)
    (hn : 1 ≤ n) :
    ellipticDominantZeroMode κ n =
      (1/(2*(Real.pi : ℂ))) * ∫ t : ℝ, E_unit κ (I*(t : ℂ)) *
        ∑ e ∈ n.divisors, ((n : ℂ) ^ (I*(t : ℂ))) *
          ((e : ℂ) ^ (-2*I*(t : ℂ))) := by
  simpa [splitEllipticDominantZeroMode_const_one] using
    splitEllipticDominantZeroMode_const_eq_vertical_integral hκ (A := 1)
      (by norm_num) n hn

private theorem exists_unitEllipticContinuation (k κ : ℕ) (hk : 1 ≤ k) (hκ : 2 ≤ κ) :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | -1 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun m : ℕ => ellipticDominantDirichletCoeff k κ (m+1) *
          (((m+1 : ℕ) : ℂ) ^ (-s))) ∧
        Integrable (fun t : ℝ => E_unit κ (I*(t : ℂ)) * symZetaVerticalProd k s t) ∧
        F s = ellipticDominantSeries k κ s ∧
        F s = (1/(2*(Real.pi : ℂ))) *
          ∫ t : ℝ, E_unit κ (I*(t : ℂ)) * symZetaVerticalProd k s t := by
  have hcomp (m : ℝ) (hm : 1 ≤ m) :
      MeromorphicOn (fun s : ℂ => E_unit κ ((s-1)/(m : ℂ)))
        {s : ℂ | -1 < s.re ∧ s.re < (3 : ℝ)/2} :=
    meromorphicOn_E_unit_affine κ hm _
  have hdec : ∃ (C B : ℝ), 0 < C ∧ 0 ≤ B ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re ≤ (5 : ℝ)/2 →
        ‖E_unit κ w‖ ≤ C * ((1 + |w.im|) ^ B) * Real.exp (-(Real.pi/2)*|w.im|) := by
    simpa using exists_E_const_vertical_exp_decay hκ 0
  obtain ⟨F,hF,h⟩ := exists_elliptic_meromorphicContinuation k hk
    (analyticOnNhd_E_unit hκ) hcomp hdec (unitElliptic_divisorIntegral hκ)
  refine ⟨F,hF,fun s hs => ?_⟩
  exact h s hs

private theorem exists_unitHUContinuation (k κ : ℕ) (hk : 1 ≤ k) (hκ : 2 ≤ κ) :
    ∃ (F : ℂ → ℂ) (σ₀ : ℝ), σ₀ < 1 ∧
      MeromorphicOn F {s : ℂ | σ₀ < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        Summable (fun m : ℕ => (hyperbolicDirichletCoeff k κ (m+1) +
          unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s))) ∧
        Integrable (fun t : ℝ => H_hyp κ (I*(t : ℂ)) * symZetaVerticalProd k s t) ∧
        F s = ∑' m : ℕ, (hyperbolicDirichletCoeff k κ (m+1) +
          unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s)) ∧
        F s = (1/(2*(Real.pi : ℂ))) *
          ∫ t : ℝ, H_hyp κ (I*(t : ℂ)) * symZetaVerticalProd k s t := by
  obtain ⟨F,σ,hσ,hF,h⟩ := exists_hyperbolic_meromorphicContinuation k κ hk hκ
    (fun n hn => hyperbolic_add_unipotent_eq_vertical_integral hκ n hn)
  refine ⟨F,σ,hσ,hF,fun s hs => ?_⟩
  simpa only [hyperbolic_add_unipotent_dirichletCoeff_eq_shell] using h s hs

private theorem separate_hyperbolic_series (k κ : ℕ) (s : ℂ)
    {F G : ℂ}
    (hF : Summable (fun m : ℕ => (hyperbolicDirichletCoeff k κ (m+1) +
      unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s))))
    (hG : Summable (fun m : ℕ => unipotentDirichletCoeff k (m+1) *
      (((m+1 : ℕ) : ℂ) ^ (-s))))
    (heF : F = ∑' m : ℕ, (hyperbolicDirichletCoeff k κ (m+1) +
      unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s)))
    (heG : G = unipotentSeries k s) :
    Summable (fun m : ℕ => hyperbolicDirichletCoeff k κ (m+1) *
      (((m+1 : ℕ) : ℂ) ^ (-s))) ∧
      F-G = hyperbolicSeries k κ s := by
  have heq : (fun m : ℕ => (hyperbolicDirichletCoeff k κ (m+1) +
      unipotentDirichletCoeff k (m+1)) * (((m+1 : ℕ) : ℂ) ^ (-s)) -
      unipotentDirichletCoeff k (m+1) * (((m+1 : ℕ) : ℂ) ^ (-s))) =
    fun m : ℕ => hyperbolicDirichletCoeff k κ (m+1) *
      (((m+1 : ℕ) : ℂ) ^ (-s)) := by funext m; ring
  refine ⟨by simpa only [heq] using hF.sub hG,?_⟩
  rw [heF,heG,unipotentSeries,hyperbolicSeries,← hF.tsum_sub hG,heq]

private theorem unitEvenKernel_eq_symmetrized (κ : ℕ) (t : ℝ) :
    (unitEvenKernel κ t : ℂ) =
      ((E_unit κ (I*(t : ℂ)) + H_hyp κ (I*(t : ℂ))) +
       (E_unit κ (I*((-t : ℝ) : ℂ)) + H_hyp κ (I*((-t : ℝ) : ℂ)))) / 2 := by
  have hc : I*((-t : ℝ) : ℂ) = conj (I*(t : ℂ)) := by
    simp [Complex.conj_I, map_mul]
  rw [H_hyp_imaginary, H_hyp_imaginary, hc, E_unit_conj]
  unfold unitEvenKernel
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply, pow_two] <;> ring

private theorem analytic_patch_of_vanishing_simple {F : ℂ → ℂ}
    (hF : MeromorphicAt F 1)
    (hlim : Tendsto (fun z : ℂ => (z-1)*F z) (𝓝[≠] 1) (𝓝 0)) :
    ∃ c : ℂ, AnalyticAt ℂ (Function.update F 1 c) 1 := by
  have hA : MeromorphicAt (fun z : ℂ => z-1) 1 := by fun_prop
  have h := (tendsto_zero_iff_meromorphicOrderAt_pos (hA.mul hF)).mp hlim
  rw [meromorphicOrderAt_mul hA hF, meromorphicOrderAt_id_sub_const] at h
  have ho : 0 ≤ meromorphicOrderAt F 1 := by
    by_cases ht : meromorphicOrderAt F 1 = ⊤
    · rw [ht]
      exact le_top
    · rw [← WithTop.coe_untop₀_of_ne_top ht] at h ⊢
      have h' : (0 : ℤ) < 1+(meromorphicOrderAt F 1).untop₀ := by exact_mod_cast h
      exact_mod_cast (show 0 ≤ (meromorphicOrderAt F 1).untop₀ by omega)
  obtain ⟨c,hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hF ho
  refine ⟨c,(meromorphicAt_update_point F 1 c 1 hF).analyticAt ?_⟩
  rw [continuousAt_iff_punctured_nhds,Function.update_self]
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Function.update_of_ne hz c F).symm

end

end TruthMines.Results.BeyondEndoscopySymPower
