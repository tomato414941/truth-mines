module

public import TruthMines.Results.VacuumOpticalContinuation.JacobiCost

/-! # Removing the quadratic interpolant on each ray -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

def quad (f : ℝ → ℝ) : ℝ := 4*(f 1 - 2*f (1/2) + f 0)
def affine (f : ℝ → ℝ) (t : ℝ) : ℝ := f 1 - f 0 + quad f * (t - 1/2)

def adjust (c : ℝ) (f : ℝ → ℝ) (t : ℝ) := f t - c*t^2/2

theorem adjust_deriv {f : ℝ → ℝ} {t a : ℝ} (ha : HasDerivAt f a t) (c : ℝ) :
    HasDerivAt (adjust c f) (a-c*t) t := by
  have d := ha.sub ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul c).div_const 2)
  simp only [one_mul,mul_one,Pi.mul_def] at d
  unfold adjust
  simp only [sq]
  rw [show a-c*t = a-c*(t+t)/2 by ring]
  exact d

theorem unit_gap {t s : ℝ} (ht : t ∈ seg) (hs : s ∈ seg) : |t-s| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,hs.1,hs.2]

variable {f F H e h K : ℝ → ℝ}

private theorem pin_drift (df : ∀ t ∈ seg, HasDerivAt f (F t) t)
    {B c : ℝ} (hB : 0 ≤ B) (w : ∀ t ∈ seg, ∀ s ∈ seg,
      ((F t-c*t)-(F s-c*s))^2 ≤ |t-s| * B) : |quad f - c| ≤ 2*Real.sqrt B := by
  have part (a b : ℝ) (ha : a ∈ seg) (hb : b ∈ seg) (hab : a < b) :
      ∃ x ∈ seg, F x-c*x = (adjust c f b - adjust c f a)/(b-a) := by
    have sub := Icc_subset_Icc ha.1 hb.2
    have hd (x : ℝ) (hx : x ∈ Icc a b) := adjust_deriv (df x (sub hx)) c
    obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope (adjust c f) (fun t => F t-c*t)
      hab (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
      (fun _ hx => hd _ (Ioo_subset_Icc_self hx))
    exact ⟨x,sub (Ioo_subset_Icc_self hx),eq⟩
  have mid : (1/2:ℝ) ∈ seg := by norm_num [seg]
  obtain ⟨x,hx,ex⟩ := part 0 (1/2) start mid (by norm_num)
  obtain ⟨y,hy,ey⟩ := part (1/2) 1 mid finish (by norm_num)
  have h0 := (w y hy x hx).trans (mul_le_of_le_one_left hB (unit_gap hy hx))
  have ha : |(F y-c*y)-(F x-c*x)| ≤ Real.sqrt B :=
    le_of_sq_le_sq (by rw [sq_abs,Real.sq_sqrt hB];exact h0) (by positivity)
  rw [ey,ex] at ha
  unfold adjust at ha
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,sub_zero] at ha
  unfold quad
  rw [abs_le] at ha ⊢
  constructor <;> linarith only [ha.1,ha.2]

theorem Ray.fitted (r : Ray F H e h K) (df : ∀ t ∈ seg, HasDerivAt f (F t) t)
    {t s : ℝ} (ht : t ∈ seg) (hs : s ∈ seg) :
    |(F t-quad f*t)-(F s-quad f*s)| ≤ Real.sqrt (90000000*total K)*Real.sqrt |t-s| := by
  let B := 10000000*total K
  have hb : 0 ≤ B := mul_nonneg (by norm_num) r.energy_pos
  obtain ⟨c,hc⟩ := r.linear_drift
  have hp := pin_drift df hb hc
  have hh := hc t ht s hs
  have ha : |(F t-c*t)-(F s-c*s)| ≤ Real.sqrt B*Real.sqrt |t-s| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hb, Real.sq_sqrt (abs_nonneg _),mul_comm B]
    exact hh
  have u : |t-s| ≤ Real.sqrt |t-s| :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (abs_nonneg _), sq]
                       exact mul_le_of_le_one_left (abs_nonneg _) (unit_gap ht hs))
      (by positivity)
  have v := mul_le_mul hp u (abs_nonneg _) (by positivity)
  rw [← abs_mul] at v
  have hm : Real.sqrt (90000000*total K) = 3*Real.sqrt B := by
    rw [show 90000000*total K = 9*B by unfold B;ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 9), show Real.sqrt 9 = 3 by rw [show (9:ℝ)=3^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  rw [hm]
  rw [abs_le] at v ha ⊢
  constructor <;> linarith only [ha.1,ha.2,v.1,v.2]

end TruthMines.Results.VacuumOpticalContinuation
