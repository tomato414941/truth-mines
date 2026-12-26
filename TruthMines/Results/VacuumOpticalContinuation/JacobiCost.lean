module

public import TruthMines.Results.VacuumOpticalContinuation.Segment

/-! # Control of squared Jacobi speeds with free endpoints -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

/-- Scalar consequences of the Jacobi equation. Along a null generator
take f to be a bounded squared screen length, F its derivative and H twice
the squared speed. K pays for curvature, not for any initial velocity. -/
structure Ray (F H e h K : ℝ → ℝ) : Prop where
  cF : ContinuousOn F seg
  cH : ContinuousOn H seg
  ce : ContinuousOn e seg
  ch : ContinuousOn h seg
  cK : ContinuousOn K seg
  derivF : ∀ t ∈ seg, HasDerivAt F (H t + e t) t
  derivH : ∀ t ∈ seg, HasDerivAt H (h t) t
  length : ∀ t ∈ seg, F t^2 ≤ 4*H t
  acc : ∀ t ∈ seg, e t^2 ≤ K t
  speed : ∀ t ∈ seg, h t^2 ≤ K t * H t

namespace Ray

variable {F H e h K : ℝ → ℝ} (r : Ray F H e h K)

include r

theorem Hpos (t : ℝ) (ht : t ∈ seg) : 0 ≤ H t := by
  linarith only [r.length t ht, sq_nonneg (F t)]

theorem Kpos (t : ℝ) (ht : t ∈ seg) : 0 ≤ K t :=
  (sq_nonneg _).trans (r.acc t ht)

theorem energy_pos : 0 ≤ total K := cum_nonneg r.Kpos

theorem virial :
    (1/2) * total (fun t => (H t)^2) - 5*total K ≤ F 1*H 1 - F 0*H 0 := by
  let P (t : ℝ) := (H t+e t)*H t + F t*h t
  have cp : ContinuousOn P seg := ((r.cH.add r.ce).mul r.cH).add (r.cF.mul r.ch)
  have d : ∀ t ∈ seg, HasDerivAt (fun t => F t*H t) (P t) t :=
    fun _ ht => (r.derivF _ ht).mul (r.derivH _ ht)
  rw [← cum_ftc d cp,← cum_mul,← cum_mul,← cum_sub (u := fun t => 1/2 * H t^2) (v := fun t => 5*K t)
    (continuousOn_const.mul (r.cH.pow 2)) (continuousOn_const.mul r.cK)]
  refine cum_mono ((continuousOn_const.mul (r.cH.pow 2)).sub (continuousOn_const.mul r.cK))
    cp fun t ht => ?_
  let k := Real.sqrt (K t)
  have k2 : k^2 = K t := Real.sq_sqrt (r.Kpos t ht)
  have kk : 0 ≤ k := Real.sqrt_nonneg _
  have hk : -(F t*h t) ≤ 2*H t*k := by
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by norm_num) (r.Hpos _ ht)) kk)
    rw [neg_sq,mul_pow,mul_pow,k2]
    have h1 := mul_le_mul (r.length t ht) (r.speed t ht) (sq_nonneg _)
      (mul_nonneg (by norm_num) (r.Hpos t ht))
    linarith only [h1]
  change 1/2*H t^2 - 5*K t ≤ (H t+e t)*H t + F t*h t
  linarith only [hk, r.acc t ht,k2,sq_nonneg (H t/2 + e t),sq_nonneg (H t/2 - 2*k)]

theorem variation {M : ℝ} (hm : 0 ≤ M) (hM : ∀ t ∈ seg, H t ≤ M^2)
    {s t : ℝ} (ht : t ∈ seg) (hs : s ∈ seg) :
    |H t^2-H s^2| ≤ M*((1/64)*total (fun y => H y^2) + 64*total K) := by
  let w (t : ℝ) := M*((1/64)*H t^2 + 64*K t)
  have cw : ContinuousOn w seg := continuousOn_const.mul
    ((continuousOn_const.mul (r.cH.pow 2)).add (continuousOn_const.mul r.cK))
  have ew : total w = M*((1/64)*total (fun y => H y^2) + 64*total K) := by
    unfold w
    rw [cum_mul,cum_add (u := fun t => 1/64*H t^2) (v := fun t => 64*K t) (continuousOn_const.mul (r.cH.pow 2)) (continuousOn_const.mul r.cK),
      cum_mul, cum_mul]
  rw [← ew]
  rw [sq, sq]
  refine diff_total (f := fun t => H t*H t) (u := fun t => h t*H t+H t*h t)
    (fun z hz => (r.derivH z hz).mul (r.derivH z hz))
    ((r.ch.mul r.cH).add (r.cH.mul r.ch)) cw ?_ ht hs
  intro x hx
  have hp := r.Hpos x hx
  have hk := r.Kpos x hx
  have he : |h x| ≤ M*Real.sqrt (K x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hk,mul_comm]
    exact (r.speed x hx).trans (mul_le_mul_of_nonneg_left (hM x hx) hk)
  rw [show h x*H x+H x*h x = 2*H x*h x by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*H x)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  unfold w
  have h0 := mul_nonneg hm (sq_nonneg (H x/8 - 8*Real.sqrt (K x)))
  have k2 := congrArg (fun z => M*z) (Real.sq_sqrt hk)
  linarith only [h0,k2]

private theorem peak {M : ℝ} {a : ℝ} (hm : 0 ≤ M) (ha : a ∈ seg)
    (he : H a = M^2) (hM : ∀ t ∈ seg, H t ≤ M^2) :
    M^3 ≤ (1/32)*total (fun t => H t^2) + 64*total K + 64^3 := by
  have hi : 0 ≤ total (fun t => H t^2) := cum_nonneg fun _ _ => sq_nonneg _
  rcases le_total M 64 with hl|hl
  · linarith only [pow_le_pow_left₀ hm hl 3,hi,r.energy_pos]
  let u := M*((1/64)*total (fun y => H y^2) + 64*total K)
  have hv (t : ℝ) (ht : t ∈ seg) : M^4 - u ≤ H t^2 := by
    have hq := (le_abs_self _).trans (r.variation hm hM ha ht)
    rw [he] at hq
    linarith only [show (M^2)^2 - H t^2 ≤ u from hq]
  have hc : M^4 - u ≤ total (fun t => H t^2) := by
    rw [← cum_const (M^4-u)]
    exact cum_mono continuousOn_const (r.cH.pow 2) hv
  unfold u at hc
  apply le_of_mul_le_mul_left _ (by linarith : 0 < M)
  linarith only [hc,mul_le_mul_of_nonneg_right hl hi,hm]

/-- No endpoint condition, angular derivative of curvature, or a priori
control of the ray speeds occurs in this one-dimensional estimate. -/
theorem speed_cost : total (fun t => H t^2) ≤ 3000000 + 1000*total K := by
  obtain ⟨a,ha,ha'⟩ := (isCompact_Icc : IsCompact seg).exists_isMaxOn ⟨0,start⟩ r.cH
  let M := Real.sqrt (H a)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  have he : H a = M^2 := (Real.sq_sqrt (r.Hpos _ ha)).symm
  have hM (t : ℝ) (ht : t ∈ seg) : H t ≤ M^2 := (ha' ht).trans_eq he
  have hb (t : ℝ) (ht : t ∈ seg) : |F t * H t| ≤ 2*M^3 := by
    have hf : |F t| ≤ 2*M := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_abs]
      linarith only [r.length t ht, hM t ht]
    rw [abs_mul,abs_of_nonneg (r.Hpos _ ht)]
    exact (mul_le_mul hf (hM t ht) (r.Hpos _ ht) (by positivity)).trans (le_of_eq (by ring))
  have b1 := abs_le.mp (hb 1 finish)
  have b0 := abs_le.mp (hb 0 start)
  linarith only [b1.2,b0.1,r.peak hm ha he hM,r.virial,r.energy_pos]

private theorem uniform (hk : total K ≤ 1) (t : ℝ) (ht : t ∈ seg) : H t ≤ 1000000 := by
  obtain ⟨a,ha,ha'⟩ := (isCompact_Icc : IsCompact seg).exists_isMaxOn ⟨0,start⟩ r.cH
  let M := Real.sqrt (H a)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  have he : H a = M^2 := (Real.sq_sqrt (r.Hpos _ ha)).symm
  have hM (z : ℝ) (hz : z ∈ seg) : H z ≤ M^2 := (ha' hz).trans_eq he
  have hs := r.peak hm ha he hM
  have hle : M ≤ 1000 := by
    by_contra! u
    linarith only [pow_le_pow_left₀ (by norm_num) u.le 3, hs,r.speed_cost,hk]
  exact (hM t ht).trans ((pow_le_pow_left₀ hm hle 2).trans (by norm_num))

theorem remove_constant :
    ∃ c : ℝ, total (fun t => (H t-c)^2) ≤ 4000000 * total K := by
  rcases le_total 1 (total K) with hk | hk
  · refine ⟨0, ?_⟩
    simp only [sub_zero]
    linarith only [r.speed_cost,hk]
  have hi : total (fun t => (h t)^2) ≤ 1000000*total K := by
    rw [← cum_mul]
    refine cum_mono (r.ch.pow 2) (continuousOn_const.mul r.cK) fun t ht => ?_
    rw [mul_comm]
    exact (r.speed t ht).trans (mul_le_mul_of_nonneg_left (r.uniform hk t ht) (r.Kpos t ht))
  refine ⟨H 0, ?_⟩
  rw [← cum_const (4000000 * total K)]
  refine cum_mono ((r.cH.sub continuousOn_const).pow 2) continuousOn_const fun t ht => ?_
  have u := diff_power r.derivH r.ch ht start
  rw [sub_zero, abs_of_nonneg ht.1] at u
  have hp := cum_nonneg (u := fun t => h t^2) fun _ _ => sq_nonneg _
  exact (u.trans (mul_le_of_le_one_left hp ht.2)).trans
    (by linarith only [hi,r.energy_pos])

/-- The derivative modulo an affine function has a half-Hölder constant
controlled by the square root of integrated curvature, even for large flux. -/
theorem linear_drift :
    ∃ c : ℝ, ∀ t ∈ seg, ∀ s ∈ seg, ((F t-c*t)-(F s-c*s))^2 ≤ |t-s| *(10000000*total K) := by
  obtain ⟨c,hc⟩ := r.remove_constant
  let U (t : ℝ) := H t + e t - c
  have cu : ContinuousOn U seg := (r.cH.add r.ce).sub continuousOn_const
  have du : ∀ t ∈ seg, HasDerivAt (fun y => F y-c*y) (U t) t := by
    intro z hz
    have hh := (r.derivF z hz).sub ((hasDerivAt_id' z).const_mul c)
    rw [mul_one] at hh
    exact hh
  have hu : total (fun x => U x^2) ≤ 10000000*total K := by
    have ca : ContinuousOn (fun t => 2*(H t-c)^2) seg :=
      continuousOn_const.mul ((r.cH.sub continuousOn_const).pow 2)
    have cb : ContinuousOn (fun t => 2*K t) seg := continuousOn_const.mul r.cK
    refine le_trans (b := total (fun t => 2*(H t-c)^2+2*K t)) ?_ ?_
    · refine cum_mono (cu.pow 2) (ca.add cb) ?_
      intro t ht
      change (H t + e t - c)^2 ≤ 2*(H t-c)^2+2*K t
      linarith only [r.acc t ht, sq_nonneg (H t-c-e t)]
    rw [cum_add ca cb,cum_mul,cum_mul]
    linarith only [hc,r.energy_pos]
  exact ⟨c, fun _ ht _ hs => (diff_power du cu ht hs).trans
    (mul_le_mul_of_nonneg_left hu (abs_nonneg _))⟩

end Ray

end TruthMines.Results.VacuumOpticalContinuation
