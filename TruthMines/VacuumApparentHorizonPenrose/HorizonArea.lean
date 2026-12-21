module

public import TruthMines.VacuumApparentHorizonPenrose.OutermostMOTSFoliation

/-!
# Area versus mass, with the radial projection loss included

The width 4/1000 costs at most 8/395 in the exponential factor. Thus the
area divided by 4π is at least (395·387)/10⁶, exceeding (2m)² < 388²/10⁶.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


private lemma ax_projection_factor (hc : AxisymmetricCoreBounds) :
    387 / 395 ≤ Real.exp (-2 * ∫ s in (-411 / 1000 : ℝ)..(-407 / 1000), (axR s)⁻¹) := by
  have hc0 : Continuous (fun s : ℝ => (axR s)⁻¹) :=
    (contDiff_inv_radialProfile (ax_admissible hc)).continuous
  have hle : (∫ s in (-411 / 1000 : ℝ)..(-407 / 1000), (axR s)⁻¹) ≤
      ∫ _ in (-411 / 1000 : ℝ)..(-407 / 1000), (395 / 1000 : ℝ)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hc0.intervalIntegrable _ _)
      intervalIntegrable_const
    intro s hs
    exact inv_anti₀ (by norm_num) (hc.horizon_band_r s hs).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact le_trans (by linarith) (Real.add_one_le_exp _)

theorem SolvesAxGraph.area_lower {f : ℝ → ℝ} (hf : SolvesAxGraph f)
    (hc : AxisymmetricCoreBounds) :
    4 * Real.pi * (395 / 1000) * (387 / 1000) ≤
      riemannianSurfaceAreaP3 axMetric (hf.surface hc) := by
  have h := riemannianSurfaceAreaP3_axisymmetric_lower_bound axCScale_pos
    (show (0 : ℝ) < 395 / 1000 by norm_num) (ax_admissible hc) hf.c2 hf.bounds
    (fun ρ hρ => (hc.horizon_band_r ρ hρ).1)
  refine le_trans ?_ h
  calc
    _ = 4 * Real.pi * (395 / 1000) ^ 2 * (387 / 395) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ax_projection_factor hc) (by positivity)

theorem SolvesAxGraph.area_gt {f : ℝ → ℝ} (hf : SolvesAxGraph f)
    (hc : AxisymmetricCoreBounds) :
    16 * Real.pi * axADM ^ 2 < riemannianSurfaceAreaP3 axMetric (hf.surface hc) := by
  obtain ⟨hm,hm'⟩ := axADM_pos_and_bound hc
  have hsq : (2 * axADM) ^ 2 < (395 / 1000) * (387 / 1000) := by
    exact (pow_le_pow_left₀ (by positivity) hm'.le 2).trans_lt (by norm_num)
  refine lt_of_lt_of_le ?_ (hf.area_lower hc)
  linarith only [mul_lt_mul_of_pos_left hsq Real.pi_pos]

end TruthMines.VacuumApparentHorizonPenrose
