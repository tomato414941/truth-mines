module

public import TruthMines.ZetaMultiplicity.Continuation
public import TruthMines.ZetaMultiplicity.Probe
import all TruthMines.ZetaMultiplicity.Series
import all TruthMines.Core.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
import all TruthMines.Core.NumberTheory.Transcendence.Arith.Prime.Summable
import TruthMines.Core.NumberTheory.Transcendence.Arith.Thesis.LTheory
import Mathlib.Tactic.Linarith

/-! # Uniform bounds away from the pole by the Euler product -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open Arith.Prime.PIT.Analytic Filter

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem zeta_clear {s : ℂ} (hs : 1 < s.re) : Clear (zeta K) s := by
  let := Thesis.assemblyStepLTheory.{0}
  exact ⟨zeta_analytic K (by rintro rfl; simp at hs), Hecke.L_ne_zero _ _ hs⟩

private lemma log_inv {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    -Real.log ‖zeta K s‖ ≤ ∑' v : FinPlace K, normReal v ^ (-(3/2 : ℝ)) := by
  let := Thesis.assemblyStepLTheory.{0}
  have h : 1 < s.re := by linarith
  have he : HasProd (fun v : FinPlace K => d v s) (zeta K s)⁻¹ := by
    refine (Tendsto.inv₀ ((1 : Hecke K).L_empty_hasProd h) (zeta_clear K h).ne).congr ?_
    intro t
    simp [d_eq]
  have hu : Summable (fun v : FinPlace K => normReal v ^ (-(3/2 : ℝ))) :=
    FinPlace.summable_absNorm K (by norm_num)
  rw [← Real.log_inv, ← norm_inv]
  apply le_trans (b := Real.log (Real.exp (∑' v : FinPlace K, normReal v ^ (-(3/2 : ℝ)))))
    _ (Real.log_exp _).le
  apply Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero (zeta_clear K h).ne))
  refine le_of_tendsto_of_tendsto he.norm hu.hasSum.rexp (Eventually.of_forall ?_)
  intro t
  change ‖∏ v ∈ t, d v s‖ ≤ ∏ v ∈ t, Real.exp (normReal v ^ (-(3/2 : ℝ)))
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  refine (norm_add_le (1 : ℂ) (-x v s)).trans ?_
  rw [norm_one, norm_neg, add_comm]
  exact (add_le_add_left (x_bound v hs) _).trans (Real.add_one_le_exp _)

theorem zeta_increment :
    ∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → Real.log ‖zeta K (s + 2)‖ - Real.log ‖zeta K s‖ ≤ C := by
  refine ⟨Real.log ‖dedekindZeta K (2 : ℝ)‖ +
    (∑' v : FinPlace K, normReal v ^ (-(3/2 : ℝ))), fun s hs => ?_⟩
  have h : 1 < (s+2).re := by norm_num [hs]
  rw [sub_eq_add_neg]
  refine add_le_add (Real.log_le_log (norm_pos_iff.mpr (zeta_clear K h).ne) ?_) (log_inv K hs.ge)
  rw [zeta_eq K h]
  exact majorize K (by norm_num) (by norm_num [hs])

end TruthMines.ZetaMultiplicity
