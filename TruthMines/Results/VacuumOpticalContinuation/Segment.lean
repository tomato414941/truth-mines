module

public import TruthMines.Results.VacuumOpticalContinuation.Statement.Readings
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-! # One-dimensional estimates on compact affine segments -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Pointwise
namespace TruthMines.Results.VacuumOpticalContinuation

theorem start : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
theorem finish : (1:ℝ) ∈ seg := ⟨zero_le_one,le_rfl⟩

abbrev total (f : ℝ → ℝ) := ∫ x in seg, f x

variable {f u v : ℝ → ℝ} {s t : ℝ}

theorem cum_nonneg (h : ∀ t ∈ seg, 0 ≤ u t) : 0 ≤ total u :=
  setIntegral_nonneg measurableSet_Icc h

theorem cum_mono (hu : ContinuousOn u seg) (hv : ContinuousOn v seg)
    (h : ∀ t ∈ seg, u t ≤ v t) : total u ≤ total v :=
  setIntegral_mono_on (hu.integrableOn_compact isCompact_Icc)
    (hv.integrableOn_compact isCompact_Icc) measurableSet_Icc h

theorem cum_const (a : ℝ) : total (fun _ => a) = a := by
  simp [total, seg, Real.volume_real_Icc]

theorem cum_add (hu : ContinuousOn u seg) (hv : ContinuousOn v seg) :
    total (fun x => u x + v x) = total u + total v :=
  integral_add (hu.integrableOn_compact isCompact_Icc) (hv.integrableOn_compact isCompact_Icc)

theorem cum_sub (hu : ContinuousOn u seg) (hv : ContinuousOn v seg) :
    total (fun x => u x - v x) = total u - total v :=
  integral_sub (hu.integrableOn_compact isCompact_Icc) (hv.integrableOn_compact isCompact_Icc)

theorem cum_mul (a : ℝ) (u : ℝ → ℝ) : total (fun x => a*u x) = a*total u :=
  integral_const_mul _ _

theorem ftc {a b : ℝ} (ha : a ∈ seg) (hb : b ∈ seg) (hab : a ≤ b)
    (h : ∀ t ∈ seg, HasDerivAt f (u t) t) (hu : ContinuousOn u seg) :
    (∫ x in Icc a b, u x) = f b - f a := by
  have hs : uIcc a b ⊆ seg := by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => h t (hs ht))
    (hu.mono hs).intervalIntegrable

theorem cum_ftc (h : ∀ t ∈ seg, HasDerivAt f (u t) t) (hu : ContinuousOn u seg) :
    total u = f 1 - f 0 := ftc start finish zero_le_one h hu

theorem diff_total (h : ∀ t ∈ seg, HasDerivAt f (u t) t) (hu : ContinuousOn u seg)
    (hv : ContinuousOn v seg) (hh : ∀ t ∈ seg, |u t| ≤ v t)
    (ht : t ∈ seg) (hs : s ∈ seg) :
    |f t - f s| ≤ total v := by
  wlog st : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this hs ht (le_of_not_ge st)
  have sub := Icc_subset_Icc hs.1 ht.2
  rw [← ftc hs ht st h hu]
  have np : 0 ≤ᵐ[volume.restrict seg] v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact (abs_nonneg _).trans (hh x hx)
  refine abs_integral_le_integral_abs.trans ?_
  exact (setIntegral_mono_on ((hu.abs.mono sub).integrableOn_compact isCompact_Icc)
    ((hv.mono sub).integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun x hx => hh x (sub hx))).trans
      (setIntegral_mono_set (hv.integrableOn_compact isCompact_Icc) np
        (Eventually.of_forall sub))

/-- The Cauchy–Schwarz estimate along an arbitrary subsegment. -/
theorem diff_power (h : ∀ t ∈ seg, HasDerivAt f (u t) t) (hu : ContinuousOn u seg)
    (ht : t ∈ seg) (hs : s ∈ seg) :
    (f t - f s)^2 ≤ |t-s| * total (fun x => (u x)^2) := by
  wlog st : s ≤ t generalizing s t
  · rw [abs_sub_comm, sub_sq_comm]
    exact this hs ht (le_of_not_ge st)
  rcases st.eq_or_lt with eq | lt
  · simp [eq]
  have sub := Icc_subset_Icc hs.1 ht.2
  have hn : 0 ≤ᵐ[volume.restrict seg] fun x => (u x)^2 :=
    Eventually.of_forall fun x => sq_nonneg _
  have hi := setIntegral_mono_set ((hu.pow 2).integrableOn_compact isCompact_Icc)
    hn (Eventually.of_forall sub)
  let a := t-s
  let b := f t-f s
  have ha : 0 < a := sub_pos.mpr lt
  have h1 : IntegrableOn (fun x => a^2 * u x^2) (Icc s t) (volume : Measure ℝ) :=
    (continuousOn_const.mul ((hu.mono sub).pow 2)).integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun x => 2*a*b*u x) (Icc s t) (volume : Measure ℝ) :=
    (continuousOn_const.mul (hu.mono sub)).integrableOn_compact isCompact_Icc
  have h3 : IntegrableOn (fun _ => b^2) (Icc s t) (volume : Measure ℝ) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have h4 : IntegrableOn (fun x => a^2 * u x^2 - 2*a*b*u x) (Icc s t) (volume : Measure ℝ) :=
    h1.sub h2
  have h0 : 0 ≤ ∫ x in Icc s t, a^2*u x^2 - 2*a*b*u x + b^2 :=
    setIntegral_nonneg measurableSet_Icc fun x _ => by nlinarith only [sq_nonneg (a*u x-b)]
  rw [integral_add h4 h3,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    ftc hs ht st h hu, setIntegral_const, Real.volume_real_Icc,
    max_eq_left ha.le, smul_eq_mul] at h0
  rw [abs_of_nonneg ha.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi ha.le)
  apply le_of_mul_le_mul_left _ ha
  change a*b^2 ≤ a*(a*∫ x in Icc s t, u x^2)
  change 0 ≤ a^2 * _ - 2*a*b*b + a*b^2 at h0
  linarith only [h0]

end TruthMines.Results.VacuumOpticalContinuation
