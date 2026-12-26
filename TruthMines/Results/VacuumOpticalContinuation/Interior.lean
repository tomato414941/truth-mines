module

public import TruthMines.Results.VacuumOpticalContinuation.Drift

/-! # Extrapolation from the first half of the affine interval -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

private theorem sample_error {f F : ℝ → ℝ} {a b m : ℝ}
    (df : ∀ t ∈ seg, HasDerivAt f (F t) t)
    (hv : ∀ t ∈ seg, |F t - affine f t| ≤ m)
    (ha : a ∈ seg) (hb : b ∈ seg) (hab : a < b) :
    |(f b-f a)/(b-a) - (f 1-f 0-quad f/2+quad f*(b+a)/2)| ≤ m := by
  let L (t : ℝ) := adjust (quad f) f t - (f 1-f 0-quad f/2)*t
  have hd (t : ℝ) (ht : t ∈ seg) : HasDerivAt L (F t - affine f t) t := by
    have d := (adjust_deriv (df t ht) (quad f)).sub
      ((hasDerivAt_id' t).const_mul (f 1-f 0-quad f/2))
    rw [mul_one] at d
    rw [show F t-affine f t = F t-quad f*t-(f 1-f 0-quad f/2) by unfold affine;ring]
    exact d
  have sub := Icc_subset_Icc ha.1 hb.2
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope L (fun t => F t - affine f t) hab
    (fun _ h => (hd _ (sub h)).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (sub (Ioo_subset_Icc_self h)))
  have h := hv c (sub (Ioo_subset_Icc_self hc))
  rw [he] at h
  have hp := sub_pos.mpr hab
  rw [show (f b-f a)/(b-a) - (f 1-f 0-quad f/2+quad f*(b+a)/2) =
    (L b-L a)/(b-a) by unfold L adjust; field_simp; ring]
  exact h

theorem interior_fit {f F : ℝ → ℝ} {m t : ℝ}
    (df : ∀ u ∈ seg, HasDerivAt f (F u) u)
    (hv : ∀ u ∈ seg, |F u - affine f u| ≤ m)
    (ht : t ∈ seg) : |F t-predict f t| ≤ 9*m := by
  have h1 : (1/4:ℝ) ∈ seg := by norm_num [seg]
  have h2 : (1/2:ℝ) ∈ seg := by norm_num [seg]
  have p1 := sample_error df hv start h1 (by norm_num)
  have p2 := sample_error df hv h1 h2 (by norm_num)
  rw [sub_zero,add_zero,div_eq_mul_inv, show (1/4:ℝ)⁻¹ = 4 by norm_num] at p1
  rw [show (1/2:ℝ)-1/4 = 1/4 by norm_num,div_eq_mul_inv,
    show (1/4:ℝ)⁻¹ = 4 by norm_num] at p2
  have a : |3/2-4*t| ≤ 3 := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
  have b : |4*t-1/2| ≤ 4 := by rw [abs_le];constructor <;> linarith [ht.1,ht.2]
  have h := hv t ht
  have u := mul_le_mul a p1 (abs_nonneg _) (by norm_num)
  have v := mul_le_mul b p2 (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at u v
  unfold affine at h
  unfold predict
  rw [abs_le] at h ⊢
  have hm := (abs_nonneg _).trans p1
  constructor <;> linarith only [u.1,u.2,v.1,v.2,h.1,h.2,hm]

end TruthMines.Results.VacuumOpticalContinuation
