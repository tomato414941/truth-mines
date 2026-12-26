module

public import TruthMines.VacuumShrinkingEndContinuation.SpikeSubdivision
import Mathlib.Tactic.Linarith

/-! # Discarding a fixed initial interval in logarithmic averages -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

variable {R : ℝ} {F G : ℝ → ℝ}

private theorem overhead
    (hR : 0 < R) (hF : ∀ a, 0 < a → a ≤ R → IntervalIntegrable F volume a R)
    (hG : ∀ a, 0 < a → a ≤ R → IntervalIntegrable G volume a R)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, F t ≤ G t) :
    ∃ D : ℝ, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (∫ t in a..R, F t) ≤ D + ∫ t in a..R, G t := by
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  let b := min u R
  have hb : 0 < b := lt_min hu hR
  have hbR : b ≤ R := min_le_right _ _
  refine ⟨(∫ t in b..R, F t) - ∫ t in b..R, G t,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with a ha
  have iF := hF a ha.1 (ha.2.le.trans hbR)
  have iG := hG a ha.1 (ha.2.le.trans hbR)
  have jF := hF b hb hbR
  have jG := hG b hb hbR
  have kF := iF.trans jF.symm
  have kG := iG.trans jG.symm
  have le' := intervalIntegral.integral_mono_on ha.2.le kF kG
    fun t ht => hu' ⟨ha.1.trans_le ht.1,ht.2.trans (min_le_left u R)⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals kF jF,
    ← intervalIntegral.integral_add_adjacent_intervals kG jG]
  linarith only [le']

theorem log_comparison {α δ : ℝ} (hR : 0 < R)
    (hF : ∀ a, 0 < a → a ≤ R → IntervalIntegrable F volume a R)
    (hG : ∀ a, 0 < a → a ≤ R → IntervalIntegrable G volume a R)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, F t ≤ G t)
    (avg : ∀ᶠ a : ℝ in 𝓝[>] 0, (∫ t in a..R, G t) ≤ α*Real.log (R/a)) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ R ∧ ∀ a : ℝ, 0 < a → a < b →
      (∫ t in a..R, F t) ≤ (α+δ)*Real.log (R/a) := by
  obtain ⟨D,hd⟩ := overhead hR hF hG h
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, (∫ t in a..R, F t) ≤ (α+δ)*Real.log (R/a) := by
    filter_upwards [hd,avg,Ioo_mem_nhdsGT hR,
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (Real.log R - D/δ))]
      with a ha hG' ha' ht
    have k : D ≤ δ*Real.log (R/a) := by
      rw [mul_comm,← div_le_iff₀ hδ,Real.log_div hR.ne' ha'.1.ne']
      linarith only [ht]
    rw [add_mul]
    exact ha.trans (by rw [add_comm (α*_)]; exact add_le_add k hG')
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  exact ⟨min b R,lt_min hb hR,min_le_right _ _,
    fun _ ha hb'' => hb' ⟨ha,hb''.trans_le (min_le_left _ _)⟩⟩

end TruthMines.Results.VacuumOpticalContinuation
