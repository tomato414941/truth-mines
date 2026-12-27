module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.OpticalTest
public import TruthMines.Results.VacuumOpticalContinuation.ClosedSlice
public import TruthMines.Results.VacuumOpticalContinuation.LogComparison

/-! # The uniform logarithmic threshold for inverse affine reach -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumOpticalContinuation

namespace Atlas

open TruthMines.VacuumShrinkingEndContinuation

variable {X : Type*} [TopologicalSpace X]
  {P : Presentation X} {S₀ : Set X} {R Λ : ℝ} {Φ : V → X}

variable {ε : ℝ} {w : ℝ → ℝ}

private def majorant (w : ℝ → ℝ) (ε t : ℝ) := 512*(w t ^ 2/t) + (ε^2/8)*t⁻¹

private theorem majorant_integral (hw : ContinuousOn w (Ioc 0 R)) {a : ℝ}
    (ha : 0 < a) (haR : a ≤ R) (ε : ℝ) :
    IntervalIntegrable (majorant w ε) volume a R ∧
    (∫ t in a..R, majorant w ε t) =
      512 * (∫ t in a..R, w t ^ 2 / t) + (ε^2/8)*Real.log (R/a) := by
  have hi : ∀ t ∈ uIcc a R, 0 < t := by
    rw [uIcc_of_le haR]
    exact fun t ht => ha.trans_le ht.1
  have hu : ContinuousOn w (uIcc a R) := by
    apply hw.mono
    rw [uIcc_of_le haR]
    exact fun t ht => ⟨ha.trans_le ht.1,ht.2⟩
  have h1 : IntervalIntegrable (fun t => 512*(w t^2/t)) volume a R :=
    (continuousOn_const.mul ((hu.pow 2).div continuousOn_id (fun t ht => (hi t ht).ne'))).intervalIntegrable
  have h2 : IntervalIntegrable (fun t => (ε^2/8)*t⁻¹) volume a R :=
    (continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (hi t ht).ne'))).intervalIntegrable
  refine ⟨h1.add h2,?_⟩
  unfold majorant
  rw [intervalIntegral.integral_add h1 h2,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral_inv_eq_log_div ha haR]

private theorem majorant_avg (hR : 0 < R) (h : Average w R (ε/64)) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, (∫ t in a..R, majorant w ε t) ≤ ε^2/4 * Real.log (R/a) := by
  obtain ⟨hw,_,θ,b,hθ,hb,ha⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hR,Ioo_mem_nhdsGT hb] with a h1 h2
  have h3 := (ha a h1.1 h2.2).trans
    (mul_le_mul_of_nonneg_right hθ.le (Real.log_pos ((one_lt_div h1.1).mpr h1.2)).le)
  rw [(majorant_integral hw h1.1 h1.2.le ε).2]
  linarith only [h3]

private theorem dominate {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (h : t*v ≤ 16*w t + ε/4) :
    t*v^2 ≤ majorant w ε t := by
  have h' := pow_le_pow_left₀ (mul_nonneg ht.le hv) h 2
  unfold majorant
  rw [← mul_div_assoc,← div_eq_mul_inv,← add_div,le_div_iff₀ ht]
  linarith only [h',sq_nonneg (16*w t-ε/4)]

theorem Window.small_average (W : Window P S₀ R Λ Φ) (hs : cauchy P S₀)
    (hR : 0 < R) (hε : 0 < ε) (hw : Average w R (ε/64))
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t*windowDeformationMax4 (asDevelopment P hs) Φ (-t) ≤ 16*w t + ε/4) :
    HasSmallLogDeformationAvg4 (asDevelopment P hs) R Φ ε := by
  let H := windowDeformationMax4 (asDevelopment P hs) Φ
  let F := fun t => t * (H (-t))^2
  have hc := @continuousOn_windowDeformationMax4 X _ (asDevelopment P hs) R Λ Φ (W.toCone hs)
  have hi : ∀ a : ℝ, 0 < a → a ≤ R → IntervalIntegrable F volume a R :=
    fun _ ha hr => (hc ha hr).2.2
  refine ⟨ε^2/4+ε^2/4,by nlinarith only [sq_pos_of_pos hε],?_⟩
  refine log_comparison hR hi (fun _ ha hr => (majorant_integral hw.1 ha hr ε).1)
    ?_ (majorant_avg hR hw) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hR,h] with a ha hb
  have hn := (hc ha.1 ha.2.le).2.1 (-a) ⟨neg_le_neg ha.2.le,le_rfl⟩
  exact dominate ha.1 hn hb

end Atlas

end TruthMines.Results.VacuumOpticalContinuation
