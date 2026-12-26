module

public import TruthMines.Results.VacuumOpticalContinuation.Secant

/-! # Scale iteration at the angular origin -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

variable {f g : ℝ → Angle → ℝ} {G : Angle → ℝ} {d C m p t h : ℝ}

private theorem sample_step (b : Beam f g G d C) {x : Angle} (hx : x ∈ tile d)
    (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h) (hl : h ≤ 1)
    (hp : 0 < p) (hm : 0 ≤ m) (hg : (p*h^4)^2 * G x ≤ 3*(p*m)^2) :
    |chord f t h x - chord f t (h/2) x| ≤ 4*(m*h) := by
  have hu : Real.sqrt (G x)*h^5 ≤ 2*m*h := by
    have hu' : (p*h^4 * Real.sqrt (G x))^2 ≤ (2*p*m)^2 := by
      rw [mul_pow, Real.sq_sqrt (b.pos _ hx)]
      nlinarith only [hg,sq_nonneg (p*m)]
    have u := le_of_sq_le_sq hu' (by positivity)
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_right u hh.le]
  have h2 : h/2 ≤ 1 := by linarith
  have hj := (b.approx hx ht (half_pos hh) h2).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hh).le (half_le_self hh.le) 5)
      (Real.sqrt_nonneg _))
  rw [abs_le] at hj
  have hk := abs_le.mp ((b.approx hx ht hh hl).trans hu)
  rw [abs_le]
  constructor <;> linarith only [hj.1,hj.2,hk.1,hk.2,hu]

private theorem step_cost (hh : 0 < h) (hl : h ≤ 1) (hm : 0 ≤ m) (hc : C*p^3 ≤ m) :
    2*C*(p*h^4)^3/h^10 ≤ 2*m*h ∧ 2*C*(p*h^4)^3/(h/2)^10 ≤ 2048*m*h := by
  have u := mul_le_mul_of_nonneg_right hc (pow_nonneg hh.le 12)
  have v := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hl
    (by decide : (11:ℕ) ≤ 12)) hm
  constructor <;> rw [div_le_iff₀ (by positivity)] <;> linarith only [u,v]

private theorem step_origin {a b c e A B C D k : ℝ}
    (h0 : |a-3*b+3*c-e| ≤ 2*k) (h1 : |A-3*B+3*C-D| ≤ 2048*k)
    (hb : |b-B| ≤ 4*k) (hc : |c-C| ≤ 4*k) (he : |e-D| ≤ 4*k) : |a-A| ≤ 2078*k := by
  rw [abs_le] at *
  constructor <;> linarith

theorem Beam.step (b : Beam f g G d C) (ht : t ∈ Icc (0:ℝ) 1)
    (hh : 0 < h) (hl : h ≤ 1) (hp : 0 < p) (hd : 3*p ≤ d)
    (hm : 0 ≤ m) (hc : C*p^3 ≤ m) (hg : (∫ x in tile d, G x) ≤ (p*m)^2) :
    |chord f t h 0 - chord f t (h/2) 0| ≤ 2078*(m*h) := by
  have hp' : 0 < p*h^4 := by positivity
  have hu : p*h^4 ≤ p := mul_le_of_le_one_right hp.le (pow_le_one₀ hh.le hl)
  have hd' : 3*(p*h^4) ≤ d := by linarith
  obtain ⟨x,hx,h1,h2,h3⟩ := sample_three b.cont b.pos hg hp' hd'
  obtain ⟨e0,e1⟩ := step_cost hh hl hm hc
  rw [mul_assoc _ m h] at e0 e1
  exact step_origin ((b.chord_angle ht hh hl hp' hd' hx).trans e0)
    ((b.chord_angle ht (half_pos hh) (by linarith) hp' hd' hx).trans e1)
    (sample_step b (tile_mono (by linarith : p*h^4 ≤ d) hx) ht hh hl hp hm h1)
    (sample_step b (tile_smul (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2*(p*h^4) ≤ d) hx)
      ht hh hl hp hm h2)
    (sample_step b (tile_smul (by norm_num : (0:ℝ) ≤ 3) hd' hx) ht hh hl hp hm h3)

/-- A pointwise velocity estimate even at either endpoint of a beam. -/
theorem Beam.velocity (b : Beam f g G d C) (ht : t ∈ Icc (0:ℝ) 1)
    (hp : 0 < p) (hd : 3*p ≤ d) (hm : 0 ≤ m) (hc : C*p^3 ≤ m)
    (hg : (∫ x in tile d, G x) ≤ (p*m)^2) :
    |g t 0 - (f 1 0 - f 0 0)| ≤ 4156*m := by
  let r : ℕ → ℝ := fun i => (1/2:ℝ)^i
  have hr (i : ℕ) : 0 < r i := pow_pos (by norm_num) i
  have hl (i : ℕ) : r i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have bound (i : ℕ) :
      |chord f t (r i) 0 - (f 1 0 - f 0 0)| ≤ 4156*m*(1-r i) := by
    induction i with
    | zero => simp [r, chord]
    | succ i ih =>
      have h := b.step ht (hr i) (hl i) hp hd hm hc hg
      rw [show r (i+1) = r i / 2 by simp [r,pow_succ,div_eq_mul_inv,mul_comm]]
      rw [abs_le] at *
      constructor <;> linarith
  have f0 : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have f1 : Tendsto (fun i => Real.sqrt (G 0)*(r i)^5 + 4156*m*(1-r i)) atTop (𝓝 (4156*m)) := by
    simpa using ((f0.pow 5).const_mul (Real.sqrt (G 0))).add
      ((tendsto_const_nhds (x := (1:ℝ)) |>.sub f0).const_mul (4156*m))
  refine ge_of_tendsto f1 (Eventually.of_forall fun i => ?_)
  have ht0 := b.approx (tile_zero (by linarith : 0 ≤ d)) ht (hr i) (hl i)
  rw [abs_sub_comm] at ht0
  exact (abs_sub_le _ _ _).trans (add_le_add ht0 (bound i))

end TruthMines.Results.VacuumOpticalContinuation
